/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
import QL.P01.Pair.Signs
import QL.P01.Eight.Isometry.Basic
public import Mathlib.NumberTheory.NumberField.CMField
import QL.NumberField.Order.Embeddings
public import QLStatement.Cited.LS19
public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Text.Apply.Eight
public import QL.LinAlg.Form.Lattice

/-! # CM-orders and their lattices (Section 39.4)

An `A`-module structure on a lattice `Λ ⊆ ι → ℚ` is a ring homomorphism `ρ` from `A` to the matrices that map `Λ` into
itself. -/

public section

namespace QL.Eight

open LinearMap.BilinForm (eq_bot_of_le_perp mem_perp)
open Matrix QL.Pair Module
open scoped NumberField

variable {A : Type} [CommRing A] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {n u : ℕ}

/-- An isomorphism of `A`-lattices. -/
structure IsAIso (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (ρ : A →+* Matrix ι ι ℚ) (S' : Matrix ι' ι' ℚ)
    (Λ' : Submodule ℤ (ι' → ℚ)) (ρ' : A →+* Matrix ι' ι' ℚ) (φ : Matrix ι' ι ℚ) : Prop where
  isometry : IsIsometry S Λ S' Λ' φ
  linear : ∀ a, φ * ρ a = ρ' a * φ

/-- The form `Tr(x ȳ)` of the standard `A`-lattice, in the basis `b` of `A`. -/
@[expose] noncomputable def traceForm (bar : A ≃+* A) (b : Basis (Fin n) ℤ A) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => Algebra.trace ℤ A (b i * bar (b j))

/-- The action of `A` on the standard `A`-lattice. -/
@[expose] noncomputable def regular (b : Basis (Fin n) ℤ A) : A →+* Matrix (Fin n) (Fin n) ℚ :=
  (Int.castRingHom ℚ).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom

variable {bar : A ≃+* A} {b : Basis (Fin n) ℤ A} {S : Matrix ι ι ℚ} {Λ : Submodule ℤ (ι → ℚ)} {ρ : A →+* Matrix ι ι ℚ}

section
variable {S' : Matrix ι' ι' ℚ} {Λ' : Submodule ℤ (ι' → ℚ)} {ρ' : A →+* Matrix ι' ι' ℚ} {φ : Matrix ι' ι ℚ}

/-- Linearity is checked on a basis of `A`. -/
theorem linear_of_basis (h : ∀ k, φ * ρ (b k) = ρ' (b k) * φ) (a : A) : φ * ρ a = ρ' a * φ := by
  rw [← b.sum_repr a]
  simp only [map_sum, map_zsmul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

private theorem IsAIso.inv (hφ : IsAIso S Λ ρ S' Λ' ρ' φ) {ψ : Matrix ι ι' ℚ} (e : ψ * φ = 1) (e' : φ * ψ = 1) :
    IsAIso S' Λ' ρ' S Λ ρ ψ := by
  refine ⟨hφ.isometry.inv e e', fun a => ?_⟩
  rw [← Matrix.mul_one (ψ * _), ← e', Matrix.mul_assoc, ← Matrix.mul_assoc (ρ' a), ← hφ.linear, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, Matrix.one_mul]

theorem IsAIso.exists_inv (hφ : IsAIso S Λ ρ S' Λ' ρ' φ) (hS : S.PosDef) [Λ'.IsLattice ℚ] :
    ∃ ψ : Matrix ι ι' ℚ, ψ * φ = 1 ∧ IsAIso S' Λ' ρ' S Λ ρ ψ :=
  have ⟨ψ, e, e'⟩ := hφ.isometry.exists_inv hS
  ⟨ψ, e, hφ.inv e e'⟩

end

section Standard

open scoped ComplexOrder

theorem IsCMOrder.bar_bar [Module.Free ℤ A] [Module.Finite ℤ A] (h : IsCMOrder n bar) (x : A) : bar (bar x) = x := by
  have := h.reduced
  exact ext_hom_int fun ψ => by simp [h.map_bar]

theorem IsCMOrder.trace_pos [Module.Free ℤ A] [Module.Finite ℤ A] (h : IsCMOrder n bar) {x : A} (hx : x ≠ 0) :
    0 < Algebra.trace ℤ A (x * bar x) := by
  have := h.reduced
  have := Fintype.ofFinite (A →+* ℂ)
  obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (ext_hom_int (y := 0)) hx)
  rw [← Int.cast_pos (R := ℂ), trace_int_eq_sum_hom]
  simp only [map_mul, h.map_bar]
  exact Finset.sum_pos' (fun _ _ => mul_star_self_nonneg _)
    ⟨ψ, Finset.mem_univ _, mul_star_self_pos (.of_ne_zero (by simpa using hψ))⟩

theorem bilin_traceForm (x y : A) :
    (traceForm bar b).bilin (ratV (b.repr x)) (ratV (b.repr y)) = Algebra.trace ℤ A (x * bar y) := by
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_zsmul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_eq_mul]
  rw [Finset.sum_comm]
  simp [bilin_apply, traceForm, dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

theorem regular_mulVec (a x : A) : regular b a *ᵥ ratV (b.repr x) = ratV (b.repr (a * x)) := by
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  exact (castVec_mulVec (Int.castRingHom ℚ) ..).symm

private theorem exists_repr {y : Fin n → ℚ} (hy : y ∈ integerVectors _) : ∃ x, ratV (b.repr x) = y :=
  let ⟨u, e⟩ := mem_integerVectors_iff_ratV.1 hy
  ⟨b.equivFun.symm u, (congrArg ratV (b.equivFun.apply_symm_apply u)).trans e⟩

/-- The standard `A`-lattice is an `A`-lattice. -/
theorem IsCMOrder.standard (h : IsCMOrder n bar) (b : Basis (Fin n) ℤ A) :
    IsALattice bar (traceForm bar b) (integerVectors _) (regular b) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  refine ⟨posDef_iff_quad.2 ⟨IsSymm.ext fun i j => ?_, fun v hv => ?_⟩,
    inferInstance, fun y hy => mem_sharp.2 fun x hx => ?_,
    fun a y hy => map_mulVec_mem_std _ hy, fun a x y => ?_⟩
  · simp only [traceForm, of_apply]
    rw [← Algebra.trace_eq_of_algEquiv bar.toIntAlgEquiv, RingEquiv.coe_toIntAlgEquiv, map_mul, h.bar_bar, mul_comm]
  · obtain ⟨⟨d, hd⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
    obtain ⟨x, e⟩ := exists_repr (b := b) (y := (d : ℚ) • v) fun i => let ⟨m, e⟩ := hu i; ⟨m, by simpa using e.symm⟩
    have hx : x ≠ 0 := by
      rintro rfl
      exact smul_ne_zero hd' hv (e.symm.trans (by ext; simp [ratV]))
    have := bilin_traceForm (bar := bar) (b := b) x x
    rw [e, bilin_self, quad_smul_vec] at this
    exact pos_of_mul_pos_right (this ▸ Int.cast_pos.2 (h.trace_pos hx)) (sq_nonneg _)
  · obtain ⟨x, rfl⟩ := exists_repr (b := b) hx
    obtain ⟨y, rfl⟩ := exists_repr (b := b) hy
    exact ⟨_, bilin_traceForm ..⟩
  · suffices e : (regular b a)ᵀ * traceForm bar b = traceForm bar b * regular b (bar a) by
      rw [bilin_apply, bilin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    ext i j
    have left := bilin_traceForm (bar := bar) (b := b) (a * b i) (b j)
    have right := bilin_traceForm (bar := bar) (b := b) (b i) (bar a * b j)
    rw [map_mul bar, h.bar_bar, mul_left_comm, ← mul_assoc, ← left, ← regular_mulVec, ← regular_mulVec] at right
    have e (i) : ratV (b.repr (b i)) = Pi.single i 1 := by
      rw [b.repr_self, Finsupp.single_eq_pi_single, castVec_single, map_one]
    rw [e, e] at right
    simpa [bilin_apply, mul_apply, dotProduct, mulVec, Pi.single_apply] using right.symm

end Standard

theorem copies_mulVec (X : Matrix ι ι ℚ) (y : Fin u × ι → ℚ) (a : Fin u) :
    (fun i => (copies u ι X *ᵥ y) (a, i)) = X *ᵥ fun i => y (a, i) := one_kronecker_mulVec X y a

theorem bilin_copies (y y' : Fin u × ι → ℚ) :
    (copies u ι S).bilin y y' = ∑ a, S.bilin (fun i => y (a, i)) fun i => y' (a, i) := bilin_one_kron y y'

/-- So is `A^u`. -/
theorem IsALattice.copies (h : IsALattice bar S (integerVectors ι) ρ) (u : ℕ) :
    IsALattice bar (copies u ι S) (integerVectors _) ((copies u ι).comp ρ) := by
  refine ⟨posDef_one_kron h.posDef, inferInstance, fun y hy => mem_sharp.2 fun x hx => ?_, fun a y hy k => ?_,
    fun a x y => ?_⟩
  · choose z hz using fun a => mem_sharp.1 (h.integral (x := fun i => y (a, i)) fun i => hy _) (fun i => x (a, i))
      fun i => hx _
    exact ⟨∑ a, z a, by simp [bilin_copies, hz]⟩
  · exact (congrFun (copies_mulVec (ρ a) y k.1) k.2).symm ▸ h.maps a (fun i => y (k.1, i)) (fun i => hy _) k.2
  · simp only [RingHom.comp_apply, bilin_copies, copies_mulVec, h.adjoint]

/-- `φ` is an isomorphism of `Λ` onto `A^u`. -/
abbrev IsStdIso (bar : A ≃+* A) (b : Basis (Fin n) ℤ A) (u : ℕ) (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ))
    (ρ : A →+* Matrix ι ι ℚ) (φ : Matrix (Fin u × Fin n) ι ℚ) : Prop :=
  IsAIso S Λ ρ (copies u _ (traceForm bar b)) (integerVectors _) ((copies u _).comp (regular b)) φ

/-! ### Isomorphisms onto `A^u` as maps of modules -/

/-- The coordinates of an element of `A^u`. -/
@[expose] noncomputable def intCoord (b : Basis (Fin n) ℤ A) : (Fin u → A) →+ Fin u × Fin n → ℚ where
  toFun w k := b.repr (w k.1) k.2
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem intCoord_injective : Function.Injective (intCoord (u := u) b) := fun _ _ e =>
  funext fun i => b.ext_elem fun k => Int.cast_injective (congrFun e (i, k))

private theorem intCoord_smul (a : A) (w : Fin u → A) :
    intCoord b (a • w) = copies u _ (regular b a) *ᵥ intCoord b w := funext fun p =>
  (congrFun ((copies_mulVec _ (intCoord b w) p.1).trans (regular_mulVec a (w p.1))) p.2).symm

private theorem mem_std_iff {z} : z ∈ integerVectors _ ↔ ∃ w, intCoord (u := u) b w = z := by
  refine ⟨fun hz => ?_, fun ⟨_, e⟩ => e ▸ fun _ => ⟨_, rfl⟩⟩
  choose w hw using fun i => exists_repr (b := b) (y := fun k => z (i, k)) fun _ => hz _
  exact ⟨w, funext fun p => congrFun (hw p.1) p.2⟩

theorem bilin_intCoord (w w' : Fin u → A) : (copies u _ (traceForm bar b)).bilin (intCoord b w) (intCoord b w') =
    (∑ i, Algebra.trace ℤ A (w i * bar (w' i)) : ℤ) := by
  rw [bilin_copies, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => bilin_traceForm (w i) (w' i)

theorem ext_bilin {S S' : Matrix ι ι ℚ}
    (h : ∀ x ∈ integerVectors ι, ∀ y ∈ integerVectors ι, S.bilin x y = S'.bilin x y) :
    S = S' := by
  ext i j
  simpa [bilin_apply] using h _ (single_mem_integerVectors i) _ (single_mem_integerVectors j)

section Coords
variable {M : Type} [AddCommGroup M] {σ : A → M → M} {c : M →+ ι → ℚ}

/-- Coordinates `c` on a group `M` with an action `σ` of `A`, in which `M` is the standard lattice and `ρ` the
action. -/
structure Coords (ρ : A →+* Matrix ι ι ℚ) (σ : A → M → M) (c : M →+ ι → ℚ) : Prop where
  inj : Function.Injective c
  mem : ∀ {y}, y ∈ integerVectors ι ↔ ∃ x, c x = y
  smul : ∀ a x, ρ a *ᵥ c x = c (σ a x)

/-- `e` is an isomorphism of modules that carries the form `S` to `∑ Tr(x_i ȳ_i)`. -/
@[expose] def IsIsoOnto (bar : A ≃+* A) (S : Matrix ι ι ℚ) (σ : A → M → M) (c : M →+ ι → ℚ) (e : M → Fin u → A) :
    Prop :=
  e.Bijective ∧ (∀ x y, e (x + y) = e x + e y) ∧ (∀ a x, e (σ a x) = a • e x) ∧
    ∀ x y, (∑ i, Algebra.trace ℤ A (e x i * bar (e y i)) : ℤ) = S.bilin (c x) (c y)

theorem Coords.iso_iff (h : Coords ρ σ c) (hS : S.PosDef) {φ : Matrix (Fin u × Fin n) ι ℚ} :
    IsStdIso bar b u S (integerVectors ι) ρ φ ↔ ∃ e, IsIsoOnto bar S σ c e ∧ ∀ x, intCoord b (e x) = φ *ᵥ c x := by
  refine ⟨fun hφ => ?_, fun ⟨e, ⟨bij, _, lin, form⟩, he⟩ => ⟨⟨ext_bilin fun x hx y hy => ?form,
    le_antisymm (act_le_iff.2 fun x hx => ?into) fun z hz => ?onto⟩,
    fun a => ext_of_lattice (L := integerVectors ι) fun x hx => ?linear⟩⟩
  · choose e he using fun x => (mem_std_iff (b := b)).1 (hφ.isometry.mulVec_mem (h.mem.2 ⟨x, rfl⟩))
    refine ⟨e, ⟨⟨fun x y same => h.inj ?_, fun w => ?_⟩, fun x y =>
      intCoord_injective (b := b) (by simp [he, mulVec_add]),
      fun a x => intCoord_injective (b := b) ?_, fun x y => by rw [← bilin_intCoord, he, he, hφ.isometry.pair_eq]⟩, he⟩
    · obtain ⟨ψ, inv, -⟩ := hφ.isometry.exists_inv hS
      simpa [he, mulVec_mulVec, inv] using congrArg (ψ *ᵥ intCoord b ·) same
    · obtain ⟨y, hy, image⟩ := mem_act.1 (hφ.isometry.onto.ge (mem_std_iff.2 ⟨w, rfl⟩))
      obtain ⟨x, rfl⟩ := h.mem.1 hy
      exact ⟨x, intCoord_injective ((he x).trans image)⟩
    · rw [intCoord_smul, he, he, ← h.smul, mulVec_mulVec, hφ.linear, mulVec_mulVec, RingHom.comp_apply]
  case form =>
    obtain ⟨x, rfl⟩ := h.mem.1 hx
    obtain ⟨y, rfl⟩ := h.mem.1 hy
    refine (sesq_mulVec (.id ℚ) ..).symm.trans ?_
    rw [← he, ← he, bilin_intCoord, form]
  case into =>
    obtain ⟨x, rfl⟩ := h.mem.1 hx
    exact mem_std_iff.2 ⟨_, he x⟩
  case onto =>
    obtain ⟨w, rfl⟩ := (mem_std_iff (b := b)).1 hz
    obtain ⟨x, rfl⟩ := bij.2 w
    exact ⟨_, h.mem.2 ⟨x, rfl⟩, (he x).symm⟩
  case linear =>
    obtain ⟨x, rfl⟩ := h.mem.1 hx
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.smul, ← he, ← he, lin, intCoord_smul, RingHom.comp_apply]

theorem Coords.exists_isStdIso (h : Coords ρ σ c) (hS : S.PosDef) {e : M → Fin u → A} (he : IsIsoOnto bar S σ c e) :
    ∃ φ, IsStdIso bar b u S (integerVectors ι) ρ φ := by
  choose y hy using fun j => h.mem.1 (single_mem_integerVectors j)
  refine ⟨(of fun j => intCoord b (e (y j)))ᵀ, (h.iso_iff hS).2 ⟨e, he, fun x => ?_⟩⟩
  obtain ⟨z, hz⟩ := mem_integerVectors_iff_ratV.1 (h.mem.2 ⟨x, rfl⟩)
  obtain rfl : x = ∑ j, z j • y j := h.inj (by
    rw [← hz, pi_eq_sum_univ' (ratV z)]
    simp [hy, -zsmul_eq_mul, Int.cast_smul_eq_zsmul])
  rw [← hz, show e _ = AddMonoidHom.mk' e he.2.1 _ from rfl]
  ext
  simp only [map_sum, map_zsmul]
  simp [mulVec, dotProduct, mul_comm]

end Coords

/-- The endomorphism structure in the proof of Corollary 39.8: the sets `{ω}` for the matrices of multiplication. -/
@[expose]
noncomputable def mulStr (b : Basis (Fin n) ℤ A) (ρ : A →+* Matrix ι ι ℚ) : EndStr ι := List.ofFn fun k => {ρ (b k)}

theorem mem_rr_mulStr {X} : X ∈ rr Λ Λ (mulStr b ρ) ↔ X ∈ nn Λ Λ ∧ ∀ a, X * ρ a = ρ a * X := by
  have op {ω} : (mulStr b ρ).IsOp ω ↔ ∃ k, ρ (b k) = ω := by simp [EndStr.IsOp, mulStr]
  refine and_congr_right fun _ => ⟨fun h => linear_of_basis fun k => h _ (op.2 ⟨k, rfl⟩), fun h ω hω => ?_⟩
  obtain ⟨k, rfl⟩ := op.1 hω
  exact h _

/-- `P` is a submodule. -/
@[expose] def IsSub (ρ : A →+* Matrix ι ι ℚ) (P : Submodule ℤ (ι → ℚ)) : Prop := ∀ a, ρ a ∈ nn P P

/-! ### A submodule in a basis -/

/-- The matrices of an `A`-lattice `ℤ^m` are integral, and they are data of it. -/
theorem IsALattice.gives {m : ℕ} {S : Matrix (Fin m) (Fin m) ℚ} {ρ} (h : IsALattice bar S (integerVectors _) ρ)
    (order : IsCMOrder n bar) {table conj} (ht : ∀ k, table k = Algebra.leftMulMatrix b (b k))
    (hc : ∀ k, bar (b k) = ∑ l, conj l k • b l) {mul : Fin n → _} (hm : ∀ k, ρ (b k) = mul k) :
    ratM (S.map Rat.num) = S ∧ CMData.Gives ⟨n, table, conj, m, S.map Rat.num, fun k => (mul k).map Rat.num⟩ bar
      b ρ := by
  have form := ratM_num fun y hy i => (mem_sharp.1 (h.integral (single_mem_integerVectors i)) y hy).imp
    fun _ => (single_one_dotProduct i (S *ᵥ y)).symm.trans
  exact ⟨form, order, ht, hc, fun k => hm k ▸ (ratM_num (h.maps (b k))).symm, form.symm ▸ h⟩

/-- The columns of `B` are a basis of the submodule `P`, and `T` gives the coordinates. -/
structure InBasis (ρ : A →+* Matrix ι ι ℚ) (P : Submodule ℤ (ι → ℚ)) (B : Matrix ι ι' ℚ) (T : Matrix ι' ι ℚ) :
    Prop where
  inv : T * B = 1
  onto : act B (integerVectors _) = P
  sub : IsSub ρ P

namespace InBasis

variable {P : Submodule ℤ (ι → ℚ)} {B : Matrix ι ι' ℚ} {T : Matrix ι' ι ℚ} (h : InBasis ρ P B T)
include h

theorem back {y} (hy : y ∈ P) : T *ᵥ y ∈ integerVectors _ ∧ B *ᵥ T *ᵥ y = y := by
  obtain ⟨z, hz, rfl⟩ := mem_act.1 (h.onto.ge hy)
  rwa [mulVec_mulVec z, h.inv, one_mulVec, and_iff_left rfl]

theorem mul_eq {κ : Type} [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℚ} (hX : ∀ y ∈ integerVectors κ, X *ᵥ y ∈ P) :
    B * (T * X) = X :=
  ext_of_lattice (L := integerVectors _) fun y hy => by rw [← mulVec_mulVec, ← mulVec_mulVec, (h.back (hX y hy)).2]

private theorem mem (a : A) {y} (hy : y ∈ integerVectors _) : (ρ a * B) *ᵥ y ∈ P :=
  mulVec_mulVec y _ B ▸ h.sub a _ (h.onto.le (mulVec_mem_act hy))

theorem basis_mul (a : A) : B * (T * ρ a * B) = ρ a * B := by rw [Matrix.mul_assoc, h.mul_eq fun _ => h.mem a]

/-- The action of `A` on `P`, in the basis. -/
@[expose] def action : A →+* Matrix ι' ι' ℚ where
  toFun a := T * ρ a * B
  map_one' := by rw [map_one, Matrix.mul_one, h.inv]
  map_mul' a a' := by rw [Matrix.mul_assoc (_ * ρ a) B, h.basis_mul, map_mul]; simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' a a' := by simp [Matrix.mul_add, Matrix.add_mul]

theorem isALattice (hΛ : IsALattice bar S Λ ρ) (le : P ≤ Λ) : IsALattice bar (Bᵀ * S * B)
    (integerVectors _) h.action := by
  have mem {y} (hy : y ∈ integerVectors _) : B *ᵥ y ∈ Λ := le (h.onto.le (mulVec_mem_act hy))
  have e (a y) : B *ᵥ h.action a *ᵥ y = ρ a *ᵥ B *ᵥ y := by
    rw [mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ y) (h.basis_mul a)
  have form (y z) : (Bᵀ * S * B).bilin y z = S.bilin (B *ᵥ y) (B *ᵥ z) := (sesq_mulVec (.id ℚ) ..).symm
  refine ⟨posDef_conj hΛ.posDef h.inv, inferInstance, fun y hy => mem_sharp.2 fun z hz => ?_, fun a y hy => ?_,
    fun a y z => by rw [form, form, e, e, hΛ.adjoint]⟩
  · exact form y z ▸ mem_sharp.1 (hΛ.integral (mem hy)) _ (mem hz)
  · simpa [action, Matrix.mul_assoc] using (h.back (h.mem a hy)).1

end InBasis

/-! ### Orthogonal summands that are submodules -/

theorem IsALattice.isSub_act (h : IsALattice bar S Λ ρ) {p} (hp : ∀ a, p * ρ a = ρ a * p) : IsSub ρ (act p Λ) := by
  rintro a _ ⟨y, hy, rfl⟩
  exact ⟨_, h.maps a y hy, (mulVec_mulVec ..).trans ((congrArg (· *ᵥ y) (hp a)).trans (mulVec_mulVec ..).symm)⟩

private theorem IsALattice.isPair [Nonempty ι] (h : IsALattice bar S Λ ρ) : IsPair S Λ Λ :=
  ⟨h.posDef, h.lat, h.lat, le_rfl, inferInstance⟩

/-- As `b(a x, y) = b(x, ā y)`, the orthogonal complement of a submodule is a submodule. -/
private theorem IsALattice.isSub_perp (h : IsALattice bar S Λ ρ) {M P} (hM : IsSub ρ M) (hP : IsSub ρ P) :
    IsSub ρ (M ⊓ S.bilin.perp P) := fun a y hy => ⟨hM a y hy.1, mem_perp.2 fun x hx => by
  rw [← bar.apply_symm_apply a, ← h.adjoint]
  exact mem_perp.1 hy.2 _ (hP _ x hx)⟩

private theorem IsALattice.isSub_act_iff [Nonempty ι] (h : IsALattice bar S Λ ρ) {p} (hp : p ∈ BB S Λ Λ) :
    IsSub ρ (act p Λ) ↔ p ∈ rr Λ Λ (mulStr b ρ) := by
  have := h.lat
  rw [mem_rr_mulStr, and_iff_right hp.2.2]
  refine ⟨fun hs a => ext_of_lattice (L := Λ) fun y hy => ?_, h.isSub_act⟩
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 ((h.isPair.levelTwo.summands.mapsTo hp).1.ge hy)
  have fix {x} (hx : x ∈ act p Λ) := ((mem_act_iff h.isPair.nested hp).1 hx).2
  have kill {z} (hz : z ∈ Λ ⊓ S.bilin.perp (act p Λ)) := (mem_perp_act h.isPair.nested hp).1 hz.2
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_add, fix (hs a x hx), fix hx,
    kill (h.isSub_perp h.maps hs a z hz), kill hz, add_zero, add_zero]

/-- If `A = I₁ ⊕ I₂` with ideals `I_i`, and `1 = e₁ + e₂` with `e_i ∈ I_i`, then `e₁ e₂ ∈ I₁ ∩ I₂ = 0`, so that
`e₁² = e₁`; as `A` is connected, `e₁ ∈ {0, 1}`, and `I₁ = 0` or `I₂ = 0`. -/
private theorem IsConnected.eq_bot_or (hc : IsConnected A) {I₁ I₂ : Ideal A} (sup : I₁ ⊔ I₂ = ⊤) (inf : I₁ ⊓ I₂ = ⊥) :
    I₁ = ⊥ ∨ I₂ = ⊥ := by
  obtain ⟨e₁, h₁, e₂, h₂, e⟩ := Submodule.mem_sup.1 (sup.ge (Submodule.mem_top (x := 1)))
  have mul : e₁ * e₂ = 0 := inf.le ⟨I₁.mul_mem_right _ h₁, I₂.mul_mem_left _ h₂⟩
  rcases hc.idem e₁ (by rw [← add_zero (e₁ * e₁), ← mul, ← mul_add, e, mul_one]) with rfl | rfl
  · rw [(zero_add e₂).symm.trans e, ← Ideal.eq_top_iff_one] at h₂
    exact .inl (by rwa [h₂, inf_top_eq] at inf)
  · exact .inr (by rwa [(Ideal.eq_top_iff_one _).2 h₁, top_inf_eq] at inf)

/-- Proof of Corollary 39.8: `p ↦ p Λ` is a bijection of `𝔅_Ω(Λ, Λ)` onto the set of orthogonal summands that are
submodules. -/
theorem IsALattice.bijOn_act [Nonempty ι] (h : IsALattice bar S Λ ρ) :
    Set.BijOn (act · Λ) (BB S Λ Λ ∩ rr Λ Λ (mulStr b ρ)) {P | S.bilin.IsSummand P Λ ∧ IsSub ρ P} := by
  have B := h.isPair.levelTwo.summands
  refine ⟨fun p hp => ⟨(B.mapsTo hp.1).1, (h.isSub_act_iff hp.1).2 hp.2⟩, B.injOn.mono Set.inter_subset_left,
    fun P hP => ?_⟩
  obtain ⟨p, hp, rfl⟩ := B.surjOn ⟨hP.1, hP.1.le⟩
  exact ⟨p, ⟨hp, (h.isSub_act_iff hp).1 hP.2⟩, rfl⟩

/-! ### The maps `ψ_i : A → Λ` and `f_i : Λ → A` of an isomorphism `Λ → A^u` -/

private theorem regular_injective : Function.Injective (regular b) := fun _ _ e =>
  Algebra.leftMulMatrix_injective b (map_injective Int.cast_injective e)

/-- The `A`-linear endomorphisms of `A` are the multiplications. -/
private theorem exists_regular {Y} (hY : ∀ y ∈ ℤ^n, Y *ᵥ y ∈ integerVectors _)
    (hc : ∀ a, Y * regular b a = regular b a * Y) : ∃ a, regular b a = Y := by
  obtain ⟨a, e⟩ := exists_repr (b := b) (hY (ratV (b.repr 1)) fun _ => ⟨_, rfl⟩)
  refine ⟨a, ext_of_lattice (L := integerVectors _) fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := exists_repr (b := b) hy
  rw [regular_mulVec, mul_comm, ← regular_mulVec, e, mulVec_mulVec, ← hc, ← mulVec_mulVec, regular_mulVec, mul_one]

omit [DecidableEq ι] in
private theorem ite_mul' {κ κ' : Type} (c : Prop) [Decidable c] (X : Matrix κ ι ℚ) (Y : Matrix ι κ' ℚ) :
    (if c then X else 0) * Y = if c then X * Y else 0 := by split_ifs <;> simp

omit [DecidableEq ι] in
private theorem mul_ite' {κ κ' : Type} (c : Prop) [Decidable c] (X : Matrix κ ι ℚ) (Y : Matrix ι κ' ℚ) :
    (X * if c then Y else 0) = if c then X * Y else 0 := by split_ifs <;> simp

private def proj (i : Fin u) : Matrix (Fin n) (Fin u × Fin n) ℚ := of fun k l => if (i, k) = l then 1 else 0

private theorem proj_mul {κ : Type} (i : Fin u) (X : Matrix (Fin u × Fin n) κ ℚ) :
    proj i * X = of fun k j => X (i, k) j := by
  ext; simp [proj, mul_apply]

private theorem proj_mul_transpose (i j : Fin u) :
    proj i * (proj j)ᵀ = if i = j then (1 : Matrix (Fin n) (Fin n) ℚ) else 0 := by
  rw [proj_mul]
  ext k l
  split_ifs with e <;> simp [proj, one_apply, e, eq_comm]

private theorem copies_eq_sum (X : Matrix (Fin n) (Fin n) ℚ) : copies u _ X = ∑ i, (proj i)ᵀ * (X * proj i) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [copies, proj, mul_apply, Matrix.sum_apply, one_apply, ite_and, eq_comm]

private theorem sum_proj : ∑ i : Fin u, (proj (n := n) i)ᵀ * proj i = 1 := by
  simpa using (copies_eq_sum (u := u) (n := n) 1).symm

private theorem proj_mul_copies (i : Fin u) (X : Matrix (Fin n) (Fin n) ℚ) : proj i * copies u _ X = X * proj i := by
  simp [copies_eq_sum, Matrix.mul_sum, ← Matrix.mul_assoc, proj_mul_transpose, ite_mul']

private theorem copies_mul_proj (i : Fin u) (X : Matrix (Fin n) (Fin n) ℚ) :
    copies u _ X * (proj i)ᵀ = (proj i)ᵀ * X := by
  simp [copies_eq_sum, Matrix.sum_mul, Matrix.mul_assoc, proj_mul_transpose, mul_ite']

private theorem proj_mem (i : Fin u) {y} (hy : y ∈ integerVectors (Fin u × Fin n)) : proj i *ᵥ y ∈ integerVectors _ :=
    fun k => by
  simpa [proj, mulVec, dotProduct] using hy (i, k)

private theorem transpose_proj_mem (i : Fin u) {y} (hy : y ∈ ℤ^n) :
    (proj i)ᵀ *ᵥ y ∈ integerVectors _ := fun k => by
  by_cases e : i = k.1
  · simpa [proj, mulVec, dotProduct, Prod.ext_iff, e] using hy k.2
  · exact ⟨0, by simp [proj, mulVec, dotProduct, Prod.ext_iff, e]⟩

/-- Proof of Corollary 39.8: the `u` copies of `A`, carried to `Λ` by an isometry; `ψ i` maps `A` onto the `i`-th, and
`f i` is the `i`-th component. They are pairwise orthogonal, with sum `Λ`. -/
private structure Parts (bar : A ≃+* A) (b : Basis (Fin n) ℤ A) (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ))
    (ρ : A →+* Matrix ι ι ℚ) (ψ : Fin u → Matrix ι (Fin n) ℚ) (f : Fin u → Matrix (Fin n) ι ℚ) : Prop where
  mul : ∀ i j, f i * ψ j = if i = j then 1 else 0
  sum : ∑ i, ψ i * f i = 1
  ψ_mem : ∀ i, ∀ y ∈ integerVectors _, ψ i *ᵥ y ∈ Λ
  f_mem : ∀ i, ∀ y ∈ Λ, f i *ᵥ y ∈ integerVectors _
  ψ_lin : ∀ i a, ψ i * regular b a = ρ a * ψ i
  f_lin : ∀ i a, f i * ρ a = regular b a * f i
  adj : ∀ i, (ψ i)ᵀ * S = traceForm bar b * f i

private theorem exists_parts (h : IsALattice bar S Λ ρ) {φ : Matrix (Fin u × Fin n) ι ℚ}
    (hφ : IsStdIso bar b u S Λ ρ φ) : ∃ (ψ : Fin u → _) (f : Fin u → _), Parts bar b S Λ ρ ψ f := by
  obtain ⟨φ₁, e₁, e₂⟩ := hφ.isometry.exists_inv h.posDef
  refine ⟨fun i => φ₁ * (proj i)ᵀ, fun i => proj i * φ, fun i j => ?_, ?_, fun i y hy => ?_, fun i y hy => ?_,
    fun i a => ?_, fun i a => ?_, fun i => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc φ, e₂, Matrix.one_mul, proj_mul_transpose]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, sum_proj, Matrix.mul_one, e₁]
  · exact mulVec_mulVec y φ₁ _ ▸ (hφ.isometry.inv e₁ e₂).mulVec_mem (transpose_proj_mem i hy)
  · exact mulVec_mulVec y _ φ ▸ proj_mem i (hφ.isometry.mulVec_mem hy)
  · rw [← Matrix.mul_assoc, ← (hφ.inv e₁ e₂).linear, Matrix.mul_assoc, Matrix.mul_assoc, RingHom.comp_apply,
      copies_mul_proj]
  · rw [Matrix.mul_assoc, hφ.linear, ← Matrix.mul_assoc, RingHom.comp_apply, proj_mul_copies, Matrix.mul_assoc]
  · rw [← hφ.isometry.form, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ φ₁ᵀ, ← transpose_mul, e₂, transpose_one, Matrix.mul_one, proj_mul_copies, Matrix.mul_assoc]

namespace Parts

variable {ψ : Fin u → Matrix ι (Fin n) ℚ} {f : Fin u → Matrix (Fin n) ι ℚ}

private theorem mul_self (H : Parts bar b S Λ ρ ψ f) (i) : f i * ψ i = 1 := (H.mul i i).trans (ite_eq_left rfl)

private theorem form (H : Parts bar b S Λ ρ ψ f) (i) : (ψ i)ᵀ * S * ψ i = traceForm bar b := by
  rw [H.adj, Matrix.mul_assoc, H.mul_self, Matrix.mul_one]

private theorem mem_rr (H : Parts bar b S Λ ρ ψ f) (i j a) : ψ i * regular b a * f j ∈ rr Λ Λ (mulStr b ρ) := by
  refine mem_rr_mulStr.2 ⟨fun y hy => ?_, fun c => ?_⟩
  · obtain ⟨x, e⟩ := exists_repr (b := b) (H.f_mem j y hy)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, regular_mulVec]
    exact H.ψ_mem i _ fun _ => ⟨_, rfl⟩
  · rw [Matrix.mul_assoc, H.f_lin, ← Matrix.mul_assoc, Matrix.mul_assoc _ (regular b a), ← map_mul, mul_comm a,
      map_mul, ← Matrix.mul_assoc, H.ψ_lin, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private theorem exists_entry {X} (H : Parts bar b S Λ ρ ψ f) (hX : X ∈ rr Λ Λ (mulStr b ρ)) (i j) :
    ∃ a, regular b a = f i * X * ψ j := by
  obtain ⟨maps, linear⟩ := mem_rr_mulStr.1 hX
  refine exists_regular (fun y hy => ?_) fun a => ?_
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact H.f_mem i _ (maps _ (H.ψ_mem j y hy))
  · rw [Matrix.mul_assoc, H.ψ_lin, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, linear, ← Matrix.mul_assoc, H.f_lin,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private theorem mem_BB (H : Parts bar b S Λ ρ ψ f) (hS : S.PosDef) (i) :
    ψ i * f i ∈ BB S Λ Λ ∩ rr Λ Λ (mulStr b ρ) := by
  have hr : ψ i * f i ∈ rr Λ Λ (mulStr b ρ) := by simpa using H.mem_rr i i 1
  refine ⟨⟨?_, ?_, hr.1⟩, hr⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (f i), H.mul_self, Matrix.one_mul]
  · have e : (ψ i * f i)ᵀ * S * (ψ i * f i) = (ψ i * f i)ᵀ * S := by
      rw [transpose_mul, Matrix.mul_assoc (f i)ᵀ, H.adj]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (f i), H.mul_self, Matrix.one_mul]
    have e' := congrArg transpose e
    rw [transpose_mul, transpose_mul _ S, transpose_transpose, hS.isSymm.eq] at e'
    rw [← e', ← Matrix.mul_assoc, e]

private theorem ne_zero [NeZero n] (H : Parts bar b S Λ ρ ψ f) (i) : ψ i * f i ≠ 0 := fun e => by
  have := congrArg (f i * · * ψ i) e
  simp [← Matrix.mul_assoc, H.mul_self] at this

private theorem act_eq (H : Parts bar b S Λ ρ ψ f) (i) : act (ψ i * f i) Λ = act (ψ i) (integerVectors _) := by
  rw [act_mul]
  exact congrArg _ (le_antisymm (act_le_iff.2 (H.f_mem i)) fun y hy => mem_act.2 ⟨_, H.ψ_mem i y hy, by
    rw [mulVec_mulVec, H.mul_self, one_mulVec]⟩)

/-- The map of `A` onto its `i`-th copy. -/
private noncomputable def emb (b : Basis (Fin n) ℤ A) (ψ : Matrix ι (Fin n) ℚ) : A →+ ι → ℚ where
  toFun x := ψ *ᵥ ratV (b.repr x)
  map_zero' := by ext; simp [ratV, mulVec, dotProduct]
  map_add' x y := by ext; simp [ratV, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- The ideal of `A` that corresponds to a submodule of the `i`-th copy of `A`. -/
private noncomputable def ideal (H : Parts bar b S Λ ρ ψ f) (i : Fin u) {P : Submodule ℤ (ι → ℚ)} (hP : IsSub ρ P) :
    Ideal A where
  __ := P.toAddSubmonoid.comap (emb b (ψ i))
  smul_mem' a x hx := by
    change ψ i *ᵥ ratV (b.repr (a * x)) ∈ P
    rw [← regular_mulVec, mulVec_mulVec, H.ψ_lin, ← mulVec_mulVec]
    exact hP a _ hx

/-- None of the copies of `A` is the orthogonal sum of two nonzero submodules. -/
private theorem eq_bot_or (H : Parts bar b S Λ ρ ψ f) (hc : IsConnected A) (hS : S.PosDef) (i : Fin u)
    {P₁ P₂ : Submodule ℤ (ι → ℚ)} (h₁ : IsSub ρ P₁) (h₂ : IsSub ρ P₂) (sup : P₁ ⊔ P₂ = act (ψ i) (integerVectors _))
    (orth : P₂ ≤ S.bilin.perp P₁) : P₁ = ⊥ ∨ P₂ = ⊥ := by
  have inj {x y} (e : emb b (ψ i) x = emb b (ψ i) y) : x = y := by
    have : f i *ᵥ ψ i *ᵥ ratV (b.repr x) = f i *ᵥ ψ i *ᵥ ratV (b.repr y) := congrArg (f i *ᵥ ·) e
    simp only [mulVec_mulVec, H.mul_self, one_mulVec] at this
    exact b.ext_elem fun k => Int.cast_injective (congrFun this k)
  have onto {y} (hy : y ∈ P₁ ⊔ P₂) : ∃ x, emb b (ψ i) x = y :=
    let ⟨_, hz, e⟩ := mem_act.1 (sup.le hy)
    let ⟨x, e'⟩ := exists_repr (b := b) hz
    ⟨x, (congrArg (ψ i *ᵥ ·) e').trans e⟩
  have bot {P} (hP : IsSub ρ P) (le : P ≤ P₁ ⊔ P₂) (e : H.ideal i hP = ⊥) : P = ⊥ := eq_bot_iff.2 fun y hy => by
    obtain ⟨x, rfl⟩ := onto (le hy)
    rw [(Submodule.mem_bot _).1 (e.le hy)]
    exact map_zero _
  refine (hc.eq_bot_or (eq_top_iff.2 fun x _ => ?_) (eq_bot_iff.2 fun x hx => ?_)).imp (bot h₁ le_sup_left)
    (bot h₂ le_sup_right)
  · obtain ⟨y₁, m₁, y₂, m₂, e⟩ := Submodule.mem_sup.1
      (sup.ge (mulVec_mem_act (show ratV (b.repr x) ∈ integerVectors _ from fun _ => ⟨_, rfl⟩)))
    obtain ⟨x₁, rfl⟩ := onto (Submodule.mem_sup_left m₁)
    obtain ⟨x₂, rfl⟩ := onto (Submodule.mem_sup_right m₂)
    exact Submodule.mem_sup.2 ⟨x₁, m₁, x₂, m₂, inj ((map_add ..).trans e)⟩
  · have meet := eq_bot_of_le_perp hS.isInner.isAnisotropic (inf_le_left (a := P₁)) (inf_le_right.trans orth)
    exact inj ((meet.le ⟨hx.1, hx.2⟩).trans (map_zero _).symm)

/-- So the projections onto the copies of `A` are atoms. -/
private theorem mem_atoms [NeZero n] [Nonempty ι] (H : Parts bar b S Λ ρ ψ f) (hc : IsConnected A)
    (h : IsALattice bar S Λ ρ) (i) :
    ψ i * f i ∈ atoms (BB S Λ Λ ∩ rr Λ Λ (mulStr b ρ)) := by
  have hp := H.mem_BB h.posDef i
  refine ⟨hp, H.ne_zero i, fun q hq e => ?_⟩
  have sp := (h.bijOn_act.mapsTo hp).2
  have sq := (h.bijOn_act.mapsTo hq).2
  have hs := (isSummand_act_iff h.isPair.nested hp.1).2 ⟨q, hq.1, e, rfl⟩
  refine (H.eq_bot_or hc h.posDef i sq (h.isSub_perp sp sq) (hs.trans (H.act_eq i)) inf_le_right).imp
    (act_eq_bot h.isPair.nested).1 fun e' => h.bijOn_act.injOn hq hp ?_
  rwa [LinearMap.BilinForm.IsSummand, e', sup_bot_eq] at hs

/-- They are all the atoms, as the elements of `𝔅_Ω(Λ, Λ)` commute and their products lie in it. -/
private theorem atoms_eq [NeZero n] [Nonempty ι] (H : Parts bar b S Λ ρ ψ f) (hc : IsConnected A)
    (h : IsALattice bar S Λ ρ) :
    atoms (BB S Λ Λ ∩ rr Λ Λ (mulStr b ρ)) = Set.range fun i => ψ i * f i := by
  refine Set.Subset.antisymm (fun p hp => by_contra fun hn => hp.2.1 ?_) (Set.range_subset_iff.2 (H.mem_atoms hc h))
  rw [← Matrix.mul_one p, ← H.sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨⟨proj, linear⟩, ne, least⟩ := hp
  obtain ⟨⟨proj', linear'⟩, -, least'⟩ := H.mem_atoms hc h i
  have idems := h.isPair.levelTwo.idems
  refine (least _ ⟨idems.mul proj proj', rr_mul_rr le_rfl (Submodule.mul_mem_mul linear linear')⟩
    (by rw [← Matrix.mul_assoc, proj.1])).resolve_right fun e => ?_
  exact (least' p ⟨proj, linear⟩ ((idems.comm proj' proj).eq.trans e)).elim ne fun e => hn ⟨i, e.symm⟩

end Parts

section
variable (h : IsALattice bar S Λ ρ) {φ : Matrix (Fin u × Fin n) ι ℚ} (hφ : IsStdIso bar b u S Λ ρ φ)
include h hφ

theorem card_eq : Fintype.card ι = u * n :=
  have ⟨φ₁, e₁, e₂⟩ := hφ.isometry.exists_inv h.posDef
  by simpa using square_of_invertible φ₁ φ e₁ e₂

/-- Proof of Corollary 39.8: the ring of the `A`-linear endomorphisms has rank `D = u² n`. -/
theorem finrank_rr_mulStr : finrank ℤ (rr Λ Λ (mulStr b ρ)) = u ^ 2 * n := by
  obtain ⟨ψ, f, H⟩ := exists_parts h hφ
  let F : Matrix (Fin u) (Fin u) A →+ Matrix ι ι ℚ :=
    { toFun W := ∑ i, ∑ j, ψ i * regular b (W i j) * f j
      map_zero' := by simp
      map_add' W W' := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib] }
  have e (W i j) : f i * F W * ψ j = regular b (W i j) := by
    simp [F, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, H.mul, mul_ite']
    simp [← Matrix.mul_assoc, H.mul]
  have inj : Function.Injective F.toIntLinearMap := fun W W' e' =>
    Matrix.ext fun i j => regular_injective (b := b) (by rw [← e, ← e]; exact congrArg (f i * · * ψ j) e')
  have hr : LinearMap.range F.toIntLinearMap = rr Λ Λ (mulStr b ρ) := by
    refine le_antisymm ?_ fun X hX => ?_
    · rintro _ ⟨W, rfl⟩
      exact sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => H.mem_rr i j (W i j)
    · choose W hW using H.exists_entry hX
      refine ⟨of W, ?_⟩
      calc _ = (∑ i, ψ i * f i) * X * ∑ j, ψ j * f j := by
            simp only [Matrix.sum_mul]
            simp [F, hW, Matrix.mul_sum, Matrix.mul_assoc]
        _ = X := by rw [H.sum, Matrix.one_mul, Matrix.mul_one]
  have := Module.Free.of_basis b
  rw [← hr, LinearMap.finrank_range_of_inj inj, finrank_matrix, finrank_eq_card_basis b]
  simp [sq]

variable (hc : IsConnected A) (hu : 1 ≤ u)
include hc hu

private theorem nonempty : NeZero n ∧ Nonempty ι :=
  have : Nontrivial A := ⟨_, _, hc.ne⟩
  have pos : 0 < n := Fin.pos_iff_nonempty.2 b.index_nonempty
  ⟨⟨pos.ne'⟩, Fintype.card_pos_iff.1 (card_eq h hφ ▸ Nat.mul_pos hu pos)⟩

/-- `𝔅_Ω(Λ, Λ)` has exactly `u` atoms, with sum `1`. -/
theorem ncard_atoms : (atoms (BB S Λ Λ ∩ rr Λ Λ (mulStr b ρ))).ncard = u ∧
    ∑ᶠ p ∈ atoms (BB S Λ Λ ∩ rr Λ Λ (mulStr b ρ)), p = 1 := by
  obtain ⟨ψ, f, H⟩ := exists_parts h hφ
  obtain ⟨_, _⟩ := nonempty h hφ hc hu
  have inj : Function.Injective fun i => ψ i * f i := fun i j e => by_contra fun ne => by
    have := congrArg (f i * · * ψ i) e
    simp [← Matrix.mul_assoc, H.mul, ne] at this
  rw [H.atoms_eq hc h, Set.ncard_range_of_injective inj, finsum_mem_range inj, finsum_eq_sum_of_fintype, H.sum]
  simp

/-- Each `p Λ` is isomorphic to the standard `A`-lattice: `ψ` embeds it onto `p Λ`. -/
theorem exists_of_atom {p} (hp : p ∈ atoms (BB S Λ Λ ∩ rr Λ Λ (mulStr b ρ))) :
    ∃ ψ : Matrix ι (Fin n) ℚ, IsAIso (traceForm bar b) (integerVectors _) (regular b) S (act p Λ) ρ ψ := by
  obtain ⟨ψ, f, H⟩ := exists_parts h hφ
  obtain ⟨_, _⟩ := nonempty h hφ hc hu
  obtain ⟨i, rfl⟩ := (H.atoms_eq hc h).le hp
  refine ⟨ψ i, ⟨H.form i, ?_⟩, H.ψ_lin i⟩
  exact (H.act_eq i).symm

end

/-- The map `(φ_i p_i)_i` in the proof of Corollary 39.8, where `φ_i p_i` is given by the matrix `f i`. -/
theorem isStdIso_of_parts (hA : IsCMOrder n bar) {p : Fin u → Matrix ι ι ℚ} (hp : ∀ i, p i ∈ BB S Λ Λ)
    (orth : Pairwise fun i j => p i * p j = 0) (sum : ∑ i, p i = 1) {ψ : Fin u → Matrix ι (Fin n) ℚ}
    (hψ : ∀ i, IsAIso (traceForm bar b) (integerVectors _) (regular b) S (act (p i) Λ) ρ (ψ i))
    {f : Fin u → Matrix (Fin n) ι ℚ}
    (hf : ∀ i, ψ i * f i = p i) : IsStdIso bar b u S Λ ρ (of fun k j => f k.1 k.2 j) := by
  set φ : Matrix (Fin u × Fin n) ι ℚ := of fun k j => f k.1 k.2 j
  have pφ (i) : proj i * φ = f i := proj_mul i φ
  have inv (i) : ((traceForm bar b)⁻¹ * ((ψ i)ᵀ * S)) * ψ i = 1 := by
    rw [Matrix.mul_assoc, (hψ i).isometry.form, nonsing_inv_mul _ (hA.standard b).posDef.isUnit_det]
  have pψ (j) : p j * ψ j = ψ j := ext_of_lattice (L := integerVectors _) fun y hy => by
    obtain ⟨z, -, e⟩ := mem_act.1 ((hψ j).isometry.mulVec_mem hy)
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, (hp j).1]
  have mul (i j) : f i * ψ j = if i = j then 1 else 0 := by
    rw [← Matrix.one_mul (f i * ψ j), ← inv i, Matrix.mul_assoc, ← Matrix.mul_assoc (ψ i), hf]
    split_ifs with e
    · rw [← e, pψ]
    · rw [← pψ j, ← Matrix.mul_assoc (p i), orth e, Matrix.zero_mul, Matrix.mul_zero]
  have ext {κ : Type} {X Y : Matrix (Fin u × Fin n) κ ℚ} (e : ∀ i, proj i * X = proj i * Y) : X = Y :=
    Matrix.ext fun k j => by simpa [proj_mul] using congrFun₂ (e k.1) k.2 j
  refine ⟨⟨?_, le_antisymm (act_le_iff.2 fun y hy k => ?_) fun z hz => ?_⟩, fun a => ext fun i => ?_⟩
  · rw [copies_eq_sum, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_one S, ← sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, pφ, ← (hψ i).isometry.form,
      Matrix.mul_assoc _ (ψ i), hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hf, (hp i).2.1,
      Matrix.mul_assoc, (hp i).1]
  · obtain ⟨x, hx, e⟩ := mem_act.1 ((hψ k.1).isometry.onto.ge (mulVec_mem_act hy))
    have := congrArg (f k.1 *ᵥ ·) e
    simp only [← hf, mulVec_mulVec, ← Matrix.mul_assoc, mul, ite_true, Matrix.one_mul, one_mulVec] at this
    exact (this ▸ hx) k.2
  · refine mem_act.2 ⟨(∑ j, ψ j * proj j) *ᵥ z, ?_, ?_⟩
    · rw [sum_mulVec]
      exact sum_mem fun j _ => mulVec_mulVec z (ψ j) _ ▸
        mem_nn_iff_act.1 (hp j).2.2 ((hψ j).isometry.mulVec_mem (proj_mem j hz))
    · have : φ * (∑ j, ψ j * proj j : Matrix ι (Fin u × Fin n) ℚ) = (1 : Matrix (Fin u × Fin n) _ ℚ) := ext fun i => by
        simp [← Matrix.mul_assoc, pφ, Matrix.mul_sum, mul, ite_mul']
      rw [mulVec_mulVec, this, one_mulVec]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, RingHom.comp_apply, proj_mul_copies, Matrix.mul_assoc (regular b a),
      pφ, ← Matrix.mul_one (f i * ρ a), ← sum]
    simp only [← hf, Matrix.mul_sum, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (ρ a), ← (hψ _).linear]
    simp [← Matrix.mul_assoc, mul, ite_mul']

/-! ## Remark 39.9 -/

open NumberField in
/-- PAPER. Remark 39.9: the ring of integers of a CM field is a connected CM-order. -/
theorem isCMOrder_ringOfIntegers (K : Type) [Field K] [NumberField K] [IsCMField K] :
    IsCMOrder (finrank ℚ K) (IsCMField.ringOfIntegersComplexConj K).toRingEquiv ∧ IsConnected (𝓞 K) := by
  refine ⟨⟨inferInstance, ⟨(finBasisOfFinrankEq ℤ _ (RingOfIntegers.rank K)).equivFun.toAddEquiv⟩, fun ψ x => ?_⟩,
    zero_ne_one, fun _ => IsIdempotentElem.iff_eq_zero_or_one.1⟩
  have hψ : Function.Injective ψ :=
    (RingHom.injective_iff_ker_eq_bot ψ).2 <| Ideal.eq_bot_of_under_eq_bot (R := ℤ) <| by
    rw [Ideal.under, RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact RingHom.injective_int _
  have e := IsCMField.complexEmbedding_complexConj K (IsFractionRing.lift hψ) x
  rwa [← IsCMField.coe_ringOfIntegersComplexConj, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at e

open NumberField in
/-- Remark 39.9: for the ring of integers `A` of a CM field `K`, the form of `A^u` is `Tr h` for the standard Hermitian
form `h(x, y) = ∑ x_i ȳ_i`. -/
theorem bilin_copies_traceForm {K : Type} [Field K] [NumberField K] [IsCMField K] (b : Basis (Fin n) ℤ (𝓞 K))
    (x y : Fin u → 𝓞 K) :
    (copies u _ (traceForm (IsCMField.ringOfIntegersComplexConj K).toRingEquiv b)).bilin
      (fun k => b.repr (x k.1) k.2) (fun k => b.repr (y k.1) k.2) =
    Algebra.trace ℚ K (∑ i, (x i : K) * IsCMField.complexConj K (y i)) := by
  refine (bilin_intCoord x y).trans ?_
  rw [← map_sum, Algebra.coe_trace_int]
  simp

open NumberField in
/-- PAPER. Remark 39.9: an `A`-linear map that preserves `Tr h` preserves `h`, because
`Tr(a (h(φ x, φ y) - h(x, y))) = 0` for all `a ∈ A`. Here `h y x` is `h(x, y)`; only the linearity in `x` is used. -/
theorem eq_of_trace_eq {K : Type} [Field K] [NumberField K] {M M' : Type} [AddCommGroup M] [AddCommGroup M']
    [Module (𝓞 K) M] [Module (𝓞 K) M'] {h : M → M →ₗ[𝓞 K] K} {h' : M' → M' →ₗ[𝓞 K] K} (φ : M →ₗ[𝓞 K] M')
    (e : ∀ x y, Algebra.trace ℚ K (h' (φ y) (φ x)) = Algebra.trace ℚ K (h y x)) (x y : M) : h' (φ y) (φ x) = h y x := by
  refine sub_eq_zero.1 ((traceForm_nondegenerate ℚ K).1 _ fun z => LinearMap.congr_fun (g := 0)
    ((integralBasis K).ext fun i => ?_) z)
  have := e (RingOfIntegers.basis K i • x) y
  rw [map_smul, map_smul, map_smul (h y), Algebra.smul_def, Algebra.smul_def] at this
  rw [integralBasis_apply, Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, this, sub_self, LinearMap.zero_apply]

end QL.Eight

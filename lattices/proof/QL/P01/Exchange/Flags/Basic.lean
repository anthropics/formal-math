/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Adjoint.Chains.Chain
import QL.LinAlg.Positive.Factor
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Finiteness
public import QL.P01.Pair.Basic
public import QLStatement.P01.Text.Apply.Exchange

/-! # `π`-lattices, flags, and the filtration of `Λ ⊥ Λ'` (Section 40)

The objects of Definition 40.1, Lemma 40.2 and Theorem 40.3. Here `Λ ⊆ ι → ℚ` and `Λ' ⊆ ι' → ℚ`; their orthogonal sum
lies in `ι ⊕ ι' → ℚ`, with the Gram matrix `diag S S'`. -/

public section

namespace QL.Exchange

open Matrix QL.Pair
open scoped Pointwise

/-! ## Indices of subgroups -/

section Index

variable {M : Type} [AddCommGroup M] {A B C : Submodule ℤ M}

theorem index_mul_index (hCB : C ≤ B) (hBA : B ≤ A) : [B ∶ C] * [A ∶ B] = [A ∶ C] :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ hCB hBA

theorem index_eq_one_iff : [A ∶ B] = 1 ↔ A ≤ B := AddSubgroup.relIndex_eq_one

theorem eq_of_index_eq (hCB : C ≤ B) (hBA : B ≤ A) (same : [A ∶ C] = [A ∶ B]) (finite : [A ∶ B] ≠ 0) : C = B := by
  have tower : [B ∶ C] * [A ∶ B] = [A ∶ B] := (index_mul_index hCB hBA).trans same
  exact hCB.antisymm (index_eq_one_iff.1 ((mul_eq_right₀ finite).1 tower))

end Index

/-! ## Orthogonal sums, quotients, and the groups `F_(2i+1)` -/

variable {ι ι' : Type}

section Sums

variable {A B : Submodule ℤ (ι → ℚ)} {A' B' : Submodule ℤ (ι' → ℚ)} {θ : Layer A B ≃+ Layer A' B'}

theorem mem_osum {y} : y ∈ osum A A' ↔ y ∘ .inl ∈ A ∧ y ∘ .inr ∈ A' := Iff.rfl

theorem osum_inj : osum A A' = osum B B' ↔ A = B ∧ A' = B' := by
  refine ⟨fun same => ⟨Submodule.ext fun x => ?_, Submodule.ext fun x => ?_⟩, fun ⟨e, e'⟩ => by rw [e, e']⟩
  · simpa [mem_osum] using SetLike.ext_iff.1 same (Sum.elim x 0)
  · simpa [mem_osum] using SetLike.ext_iff.1 same (Sum.elim (0 : ι → ℚ) x)

theorem osum_le_smul {c : ℤ} (h : B ≤ c • A) (h' : B' ≤ c • A') : osum B B' ≤ c • osum A A' := by
  rintro y ⟨hy, hy'⟩
  obtain ⟨x, hx, left⟩ := h hy
  obtain ⟨x', hx', right⟩ := h' hy'
  refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
  ext (i | i)
  exacts [congrFun left i, congrFun right i]

theorem smul_le_osum {c : ℤ} (h : c • A ≤ B) (h' : c • A' ≤ B') : c • osum A A' ≤ osum B B' := by
  rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
  exact ⟨h ⟨_, hy, rfl⟩, h' ⟨_, hy', rfl⟩⟩

theorem isLattice_osum [A.IsLattice ℚ] [A'.IsLattice ℚ] : (osum A A').IsLattice ℚ := by
  let f := (LinearEquiv.sumArrowLequivProdArrow ι ι' ℚ ℚ).symm
  have osum_eq : osum A A' = (A.prod A').map (f.toLinearMap.restrictScalars ℤ) := by
    refine le_antisymm (fun y h => ⟨f.symm y, h, f.apply_symm_apply y⟩) ?_
    rintro _ ⟨y, h, rfl⟩
    exact h
  have : (A.prod A').IsLattice ℚ := ⟨Submodule.IsLattice.fg.prod Submodule.IsLattice.fg, by
    rw [Submodule.prod_coe, Submodule.span_prod_eq ℚ A.zero_mem A'.zero_mem, Submodule.IsLattice.span_eq_top,
      Submodule.IsLattice.span_eq_top, Submodule.prod_top]⟩
  exact osum_eq ▸ isLattice_linearImage f.surjective _

theorem Layer.mk_eq_zero {x} (hx : x ∈ A) : (Submodule.Quotient.mk ⟨x, hx⟩ : Layer A B) = 0 ↔ x ∈ B :=
  Submodule.Quotient.mk_eq_zero _

theorem Layer.mk_eq_mk {x y} (hx : x ∈ A) (hy : y ∈ A) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : Layer A B) = Submodule.Quotient.mk ⟨y, hy⟩ ↔ x - y ∈ B :=
  Submodule.Quotient.eq _

theorem link_left_iff {y} (h : y ∈ link θ) : y ∘ .inl ∈ B ↔ y ∘ .inr ∈ B' := by
  obtain ⟨hy, hy', linked⟩ := h
  rw [← Layer.mk_eq_zero hy, ← Layer.mk_eq_zero hy', ← linked, EmbeddingLike.map_eq_zero_iff]

theorem link_le_osum : link θ ≤ osum A A' := fun _ ⟨hy, hy', _⟩ => ⟨hy, hy'⟩

theorem osum_le_link (h : B ≤ A) (h' : B' ≤ A') : osum B B' ≤ link θ := fun _ ⟨hy, hy'⟩ =>
  ⟨h hy, h' hy', by rw [(Layer.mk_eq_zero _).2 hy, (Layer.mk_eq_zero _).2 hy', map_zero]⟩

theorem exists_mem_link_left {x} (hx : x ∈ A) : ∃ x', Sum.elim x x' ∈ link θ := by
  obtain ⟨x', image⟩ := Submodule.Quotient.mk_surjective _ (θ (Submodule.Quotient.mk ⟨x, hx⟩))
  exact ⟨x', hx, x'.2, image.symm⟩

theorem exists_mem_link_right {x'} (hx' : x' ∈ A') : ∃ x, Sum.elim x x' ∈ link θ := by
  obtain ⟨x, image⟩ := Submodule.Quotient.mk_surjective _ (θ.symm (Submodule.Quotient.mk ⟨x', hx'⟩))
  exact ⟨x, x.2, hx', θ.eq_symm_apply.1 image⟩

end Sums

/-! ## Matrices acting on subgroups -/

section Acting

variable {A B : Submodule ℤ (ι → ℚ)} {A' B' : Submodule ℤ (ι' → ℚ)} {θ : Layer A B ≃+ Layer A' B'}

theorem induces_iff [Fintype ι] {φ} : Induces φ θ ↔ ∀ x ∈ A, Sum.elim x (φ *ᵥ x) ∈ link θ :=
  ⟨fun h x hx => ⟨hx, h ⟨x, hx⟩⟩, fun h x => (h x x.2).2⟩

theorem induces_symm_iff [Fintype ι'] {ψ} : Induces ψ θ.symm ↔ ∀ x ∈ A', Sum.elim (ψ *ᵥ x) x ∈ link θ := by
  constructor
  · intro induces x hx
    obtain ⟨image_mem, image⟩ := induces ⟨x, hx⟩
    exact ⟨image_mem, hx, (θ.symm_apply_eq.1 image).symm⟩
  · intro linked x
    obtain ⟨image_mem, _, image⟩ := linked x x.2
    exact ⟨image_mem, θ.symm_apply_eq.2 image.symm⟩

variable [Fintype ι]

theorem act_bot (g : Matrix ι' ι ℚ) : act g ⊥ = ⊥ := Submodule.map_bot _

theorem index_act {g : Matrix ι' ι ℚ} (inj : Function.Injective g.mulVec) : [act g A ∶ act g B] = [A ∶ B] :=
  AddSubgroup.relIndex_map_map_of_injective (f := (g.mulVecLin.restrictScalars ℤ).toAddMonoidHom) B.toAddSubgroup
    A.toAddSubgroup inj

theorem induces_refl_iff {α : Matrix ι ι ℚ} (h : B ≤ A) : Induces α (.refl (Layer A B)) ↔ ∀ x ∈ A, α *ᵥ x - x ∈ B := by
  constructor
  · intro induces x hx
    obtain ⟨image_mem, same_class⟩ := induces ⟨x, hx⟩
    exact (Layer.mk_eq_mk image_mem hx).1 same_class.symm
  · intro diff_mem x
    have image_mem : α *ᵥ x ∈ A := by simpa using A.add_mem (h (diff_mem x x.2)) x.2
    exact ⟨image_mem, ((Layer.mk_eq_mk image_mem x.2).2 (diff_mem x x.2)).symm⟩

/-- An isomorphism `θ` is given by a matrix that induces it. -/
theorem link_eq {T : Matrix ι' ι ℚ} (h : Induces T θ) {y} :
    y ∈ link θ ↔ y ∈ osum A A' ∧ T *ᵥ (y ∘ .inl) - y ∘ .inr ∈ B' := by
  constructor
  · rintro ⟨hy, hy', linked⟩
    obtain ⟨image_mem, image⟩ := h ⟨_, hy⟩
    exact ⟨⟨hy, hy'⟩, (Layer.mk_eq_mk image_mem hy').1 (image.symm.trans linked)⟩
  · rintro ⟨⟨hy, hy'⟩, diff_mem⟩
    obtain ⟨image_mem, image⟩ := h ⟨_, hy⟩
    exact ⟨hy, hy', image.trans ((Layer.mk_eq_mk image_mem hy').2 diff_mem)⟩

/-- PAPER. Theorem 40.3, the input of part (c): every `θ : A / B → A' / B'` is induced by a matrix, if `A` is a
lattice. -/
theorem exists_induces [DecidableEq ι] [A.IsLattice ℚ] (θ : Layer A B ≃+ Layer A' B') :
    ∃ T : Matrix ι' ι ℚ, Induces T θ := by
  obtain ⟨b, hb⟩ := exists_isBasis (L := A) rfl
  obtain ⟨E, hE, -⟩ := hb.exists_inv
  choose y hy using fun j => exists_mem_link_left (θ := θ) (hb.mem j)
  let T := (of y)ᵀ * E
  have map_basis (j) : T *ᵥ b j = y j := by
    rw [show b j = (of b)ᵀ *ᵥ Pi.single j 1 by ext; simp, mulVec_mulVec, Matrix.mul_assoc, hE]
    ext; simp
  have graph_le : A ≤ (link θ).comap ((fromRows 1 T).mulVecLin.restrictScalars ℤ) := by
    refine hb.spannedLattice_eq.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    change fromRows 1 T *ᵥ b j ∈ link θ
    rw [fromRows_mulVec, one_mulVec, map_basis]
    exact hy j
  refine ⟨T, induces_iff.2 fun x hx => ?_⟩
  have graph_mem : fromRows 1 T *ᵥ x ∈ link θ := graph_le hx
  rwa [fromRows_mulVec, one_mulVec] at graph_mem

variable [Fintype ι']

theorem act_diag (X : Matrix ι ι ℚ) (X' : Matrix ι' ι' ℚ) :
    act (diag X X') (osum A A') = osum (act X A) (act X' A') := by
  refine le_antisymm (act_le_iff.2 fun y hy => ?_) ?_
  · simpa [fromBlocks_mulVec, mem_osum] using ⟨mulVec_mem_act hy.1, mulVec_mem_act hy.2⟩
  · rintro y ⟨⟨x, hx, left⟩, ⟨x', hx', right⟩⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, by simp_all [fromBlocks_mulVec]⟩

theorem act_cross (φ : Matrix ι' ι ℚ) (ψ : Matrix ι ι' ℚ) :
    act (cross φ ψ) (osum A A') = osum (act ψ A') (act φ A) := by
  refine le_antisymm (act_le_iff.2 fun y hy => ?_) ?_
  · simpa [fromBlocks_mulVec, mem_osum] using ⟨mulVec_mem_act hy.2, mulVec_mem_act hy.1⟩
  · rintro y ⟨⟨x', hx', left⟩, ⟨x, hx, right⟩⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, by simp_all [fromBlocks_mulVec]⟩

variable [DecidableEq ι']

/-- If `φ` induces `θ`, then its inverse induces `θ⁻¹`. -/
theorem Induces.symm {φ : Matrix ι' ι ℚ} {ψ : Matrix ι ι' ℚ} (h : Induces φ θ) (hψ : act ψ A' = A) (e : φ * ψ = 1) :
    Induces ψ θ.symm := by
  refine induces_symm_iff.2 fun x hx => ?_
  simpa [e] using induces_iff.1 h (ψ *ᵥ x) (hψ ▸ mulVec_mem_act hx)

omit [DecidableEq ι'] in
theorem sharp_osum [DecidableEq ι] {S : Matrix ι ι ℚ} {S' : Matrix ι' ι' ℚ} :
    sharp (diag S S') (osum A A') = osum (sharp S A) (sharp S' A') := by
  have bilin_diag (y x : ι ⊕ ι' → ℚ) :
      (diag S S').bilin y x = S.bilin (y ∘ .inl) (x ∘ .inl) + S'.bilin (y ∘ .inr) (x ∘ .inr) := by
    simp [bilin_apply, fromBlocks_mulVec, dotProduct]
  ext y
  simp only [mem_osum, mem_sharp, bilin_diag]
  refine ⟨fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun h x hx => ?_⟩
  · simpa [bilin_apply] using h (Sum.elim x 0) ⟨hx, A'.zero_mem⟩
  · simpa [bilin_apply] using h (Sum.elim 0 x) ⟨A.zero_mem, hx⟩
  · obtain ⟨n, hn⟩ := h.1 _ hx.1
    obtain ⟨n', hn'⟩ := h.2 _ hx.2
    exact ⟨n + n', by rw [hn, hn', Int.cast_add]⟩

end Acting

/-! ## `π`-lattices, flags and isometries (Definition 40.1) -/

variable [Fintype ι] [Fintype ι']
  {S π : Matrix ι ι ℚ} {S' π' : Matrix ι' ι' ℚ} {Λ : Submodule ℤ (ι → ℚ)} {Λ' : Submodule ℤ (ι' → ℚ)}
  {e s : ℕ} {V : ℕ → Submodule ℤ (ι → ℚ)} {V' : ℕ → Submodule ℤ (ι' → ℚ)} {G : ℕ → Submodule ℤ (ι ⊕ ι' → ℚ)}

theorem mem_shift {r : Submodule ℤ (Matrix ι ι ℚ)} {F : ℕ → Submodule ℤ (ι → ℚ)} {a X} :
    X ∈ shift r F a ↔ X ∈ r ∧ ∀ i, X ∈ nn (F i) (F (i + a)) := by
  rw [shift, Submodule.mem_inf, Submodule.mem_iInf]

theorem IsSeq.anti (h : IsSeq Λ π s V) {i j} (hij : i ≤ j) (hj : j ≤ s) : V j ≤ V i := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (h.lt _ hj).le.trans (ih (Nat.le_of_succ_le hj))

theorem IsSeq.le (h : IsSeq Λ π s V) {i} (hi : i ≤ s) : V i ≤ Λ := (h.anti i.zero_le hi).trans h.zero.le

theorem IsSeq.act_le (h : IsSeq Λ π s V) {i} (hi : i ≤ s) : act π Λ ≤ V i := h.last.ge.trans (h.anti hi le_rfl)

theorem swaps_cross {φ ψ} (hφ : act φ Λ = Λ') (hψ : act ψ Λ' = Λ) : Swaps Λ Λ' (cross φ ψ) := by
  simp only [Swaps, act_cross, act_bot, hφ, hψ, and_self]

theorem keeps_diag {α} {α' : Matrix ι' ι' ℚ} (hα : act α Λ = Λ) : Keeps Λ (diag α α') := by
  rw [Keeps, act_diag, act_bot, hα]

theorem IsomPi.act_act {φ : Matrix ι' ι ℚ} (hφ : φ ∈ IsomPi S Λ π S' Λ' π') : act φ (act π Λ) = act π' Λ' := by
  rw [← act_mul, hφ.2, act_mul, hφ.1.onto]

theorem IsomPi.mul {ι'' : Type} [Fintype ι''] {S'' Λ'' π''} {φ : Matrix ι' ι ℚ} {ψ : Matrix ι'' ι' ℚ}
    (hψ : ψ ∈ IsomPi S' Λ' π' S'' Λ'' π'') (hφ : φ ∈ IsomPi S Λ π S' Λ' π') : ψ * φ ∈ IsomPi S Λ π S'' Λ'' π'' :=
  ⟨hψ.1.mul hφ.1, by rw [Matrix.mul_assoc, hφ.2, ← Matrix.mul_assoc, hψ.2, Matrix.mul_assoc]⟩

variable [DecidableEq ι] [DecidableEq ι']

theorem IsomPi.inv {φ : Matrix ι' ι ℚ} {ψ : Matrix ι ι' ℚ} (h : φ ∈ IsomPi S Λ π S' Λ' π') (e : ψ * φ = 1)
    (e' : φ * ψ = 1) : ψ ∈ IsomPi S' Λ' π' S Λ π := by
  refine ⟨h.1.inv e e', ?_⟩
  calc ψ * π' = ψ * (π' * φ) * ψ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, e', Matrix.mul_one]
    _ = ψ * (φ * π) * ψ := by rw [h.2]
    _ = π * ψ := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]

/-- The set `P` of Theorem 40.3 (a) is a group. -/
@[expose]
def flagGroup (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (l : List (Submodule ℤ (ι → ℚ))) :
    Subgroup (GL ι ℚ) where
  carrier := FlagGroup S Λ π l
  one_mem' := ⟨⟨.one, by simp⟩, by simp⟩
  mul_mem' ha hb := ⟨IsomPi.mul ha.1 hb.1, fun V hV => by rw [Units.val_mul, act_mul, hb.2 V hV, ha.2 V hV]⟩
  inv_mem' {a} ha := ⟨IsomPi.inv ha.1 a.inv_mul a.mul_inv, fun V hV => by
    rw [← ha.2 V hV, ← act_mul, a.inv_mul, act_one, ha.2 V hV]⟩

/-- The set `P₁` of Theorem 40.3 (c) is a group. -/
@[expose] def residueGroup (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) : Subgroup (GL ι ℚ) where
  carrier := ResidueGroup S Λ π
  one_mem' := ⟨⟨.one, by simp⟩, fun x => ⟨by simp, by simp⟩⟩
  mul_mem' {a b} ha hb := ⟨IsomPi.mul ha.1 hb.1, fun x => by
    obtain ⟨mem_b, class_b⟩ := hb.2 x
    obtain ⟨mem_a, class_a⟩ := ha.2 ⟨_, mem_b⟩
    simp only [Units.val_mul, ← mulVec_mulVec]
    exact ⟨mem_a, class_b.trans class_a⟩⟩
  inv_mem' {a} ha :=
    have inv_mem := IsomPi.inv ha.1 a.inv_mul a.mul_inv
    ⟨inv_mem, ha.2.symm inv_mem.1.onto a.mul_inv⟩

namespace IsPi

/-- `[Λ : π Λ] = 2^u` -/
theorem relIndex_eq (h : IsPi S Λ π e) : [Λ ∶ act π Λ] = 2 ^ corank Λ π :=
  relIndex_eq_two_pow h.lat.fg h.two_le

theorem act_le (h : IsPi S Λ π e) : act π Λ ≤ Λ := mem_nn_iff_act.1 h.endo

/-- Proof of Theorem 40.3, first sentence: `π^e Λ ⊆ 2 Λ ≠ Λ`, so `u ≥ 1`. -/
theorem corank_pos [Nonempty ι] (h : IsPi S Λ π e) : 1 ≤ corank Λ π := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  have le_act : Λ ≤ act π Λ := index_eq_one_iff.1 (by rw [h.relIndex_eq, zero, pow_zero])
  have le_act_pow (n : ℕ) : Λ ≤ act (π ^ n) Λ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, act_mul]; exact ih.trans (Submodule.map_mono le_act)
  have := h.lat
  have index := index_eq_one_iff.2 ((le_act_pow e).trans h.pow_le)
  rw [relIndex_two_smul h.lat.fg, Submodule.IsLattice.finrank_of_pi ℚ] at index
  simp at index

theorem corank_le (h : IsPi S Λ π e) : corank Λ π ≤ Fintype.card ι :=
  have := h.lat
  (dimTwo_le_finrank h.lat.fg h.two_le h.act_le).trans_eq (Submodule.IsLattice.finrank_of_pi ℚ Λ)

theorem isUnit_det (h : IsPi S Λ π e) : IsUnit π.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  have span_le : Submodule.span ℚ (Λ : Set (ι → ℚ)) ≤ LinearMap.range π.mulVecLin := by
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨y, -, image⟩ := mem_act.1 (h.two_le (Submodule.smul_mem_pointwise_smul _ _ _ hx))
    refine ⟨(2⁻¹ : ℚ) • y, ?_⟩
    rw [map_smul, mulVecLin_apply, image, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    simp
  exact fun x => span_le (h.lat.span_eq_top.ge trivial)

omit [Fintype ι] [DecidableEq ι] in
/-- A vector lies in `2 Λ` if and only if its coordinates are even. -/
private theorem mem_two_smul_iff {κ : Type} [Fintype κ] (b : Module.Basis κ ℤ Λ) {y : Λ} :
    y.1 ∈ (2 : ℤ) • Λ ↔ ∀ i, (b.repr y i : ZMod 2) = 0 := by
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨z, hz, double⟩ i
    rw [show y = (2 : ℤ) • ⟨z, hz⟩ from Subtype.ext double.symm, map_smul]
    exact ⟨_, rfl⟩
  · intro even
    choose w hw using even
    rw [← b.sum_repr y, Submodule.coe_sum]
    exact sum_mem fun i _ => hw i ▸ ⟨_, (w i • b i).2, (mul_smul ..).symm⟩

/-- PAPER. Section 40: one may take `e` to be at most the rank, as `π` is nilpotent on `Λ / 2 Λ`. -/
theorem card [Nonempty ι] (h : IsPi S Λ π e) : IsPi S Λ π (Fintype.card ι) := by
  refine { h with one_le := Fintype.card_pos, pow_le := ?_ }
  have := h.lat
  let b := Module.finBasisOfFinrankEq ℤ Λ (Submodule.IsLattice.finrank_of_pi ℚ Λ)
  let f : Module.End ℤ Λ := (π.mulVecLin.restrictScalars ℤ).restrict h.endo
  let Z₂ := (LinearMap.toMatrixAlgEquiv b f).map (Int.castRingHom (ZMod 2))
  have val (n : ℕ) (x : Λ) : ((f ^ n) x).1 = π ^ n *ᵥ x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; rfl
  have pow_le_iff (n : ℕ) : act (π ^ n) Λ ≤ (2 : ℤ) • Λ ↔ Z₂ ^ n = 0 := by
    rw [← Matrix.map_pow, ← map_pow, act_le_iff]
    refine ⟨fun le => Matrix.ext fun i j => ?_, fun zero x hx => val n ⟨x, hx⟩ ▸ (mem_two_smul_iff b).2 fun i => ?_⟩
    · rw [map_apply, LinearMap.toMatrixAlgEquiv_apply]
      exact (mem_two_smul_iff b).1 (val n _ ▸ le _ (b j).2) i
    · rw [← LinearMap.toMatrix_mulVec_repr b b, ← eq_intCast (Int.castRingHom _), RingHom.map_mulVec]
      rw [show (LinearMap.toMatrix b b (f ^ n)).map _ = 0 from zero, zero_mulVec, Pi.zero_apply]
  have nilpotent : IsNilpotent Z₂ := ⟨e, (pow_le_iff e).1 h.pow_le⟩
  have charpoly_eq : Z₂.charpoly = Polynomial.X ^ Fintype.card (Fin _) :=
    sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent nilpotent).eq_zero
  simpa [pow_le_iff, charpoly_eq] using aeval_self_charpoly Z₂

/-- `Λ ⊥ Λ'` is an integral lattice. -/
theorem isPair [Nonempty ι] (h : IsPi S Λ π e) (h' : IsPi S' Λ' π' e) :
    IsPair (diag S S') (osum Λ Λ') (osum Λ Λ') ∧ osum Λ Λ' ≤ sharp (diag S S') (osum Λ Λ') := by
  have := h.lat
  have := h'.lat
  refine ⟨⟨by classical exact h.posDef.fromBlocks h'.posDef, isLattice_osum, isLattice_osum, le_rfl, inferInstance⟩,
    fun y hy => ?_⟩
  rw [sharp_osum]
  exact ⟨h.integral hy.1, h'.integral hy.2⟩

/-- The elements of `Isom_π(Λ, Λ')` are injective. -/
theorem injective (h : IsPi S Λ π e) (h' : IsPi S' Λ' π' e) {φ : Matrix ι' ι ℚ} (hφ : φ ∈ IsomPi S Λ π S' Λ' π') :
    Function.Injective φ.mulVec := by
  have := h'.lat
  obtain ⟨ψ, left_inv, -⟩ := hφ.1.exists_inv h.posDef
  exact Function.LeftInverse.injective (g := ψ.mulVec) fun x => by rw [mulVec_mulVec, left_inv, one_mulVec]

end IsPi

theorem act_two : act (2 : Matrix ι ι ℚ) Λ = (2 : ℤ) • Λ := by
  ext y
  simp only [mem_act, Submodule.mem_smul_pointwise_iff_exists, ← one_add_one_eq_two (R := Matrix ι ι ℚ), add_mulVec,
    one_mulVec, two_smul]

/-- PAPER. Section 40: every integral lattice is a `π`-lattice for `π = 2` and `e = 1`. -/
theorem isPi_two (hS : S.PosDef) [Λ.IsLattice ℚ] (h : Λ ≤ sharp S Λ) : IsPi S Λ 2 1 where
  posDef := hS
  lat := ‹_›
  integral := h
  endo := mem_nn_iff_act.2 (act_two.trans_le (Submodule.smul_le_self_of_tower ..))
  one_le := le_rfl
  two_le := act_two.ge
  pow_le := by rw [pow_one, act_two]

/-! ## The ring `𝔯` and the filtration `F` of Lemma 40.2 -/

theorem omega_eq : omega π π' = [{diag π π'}, {diag 1 0, diag 0 1}] := by simp [omega, endStr, omegaList]

theorem valid_omega : (omega π π').Valid := by
  simp [EndStr.Valid, omega_eq]

/-- PAPER. Proof of Lemma 40.2: `𝔯` consists of the endomorphisms of `L` that commute with `π_L`. -/
theorem mem_ring [Nonempty ι] {X} : X ∈ ring Λ π Λ' π' ↔
    X ∈ nn (osum Λ Λ') (osum Λ Λ') ∧ X * diag π π' = diag π π' * X := by
  have two_projections : (diag 1 0 : Matrix (ι ⊕ ι') _ ℚ) ≠ diag 0 1 := fun h => one_ne_zero (fromBlocks_inj.1 h).1
  have not_singleton (ω) : ({ω} : Finset (Matrix (ι ⊕ ι') _ ℚ)) ≠ {diag 1 0, diag 0 1} :=
    ne_of_apply_ne Finset.card (by simp [Finset.card_pair two_projections])
  simp [ring, mem_rr, EndStr.IsOp, omega_eq, not_singleton]

/-- The endomorphisms of a lattice that commute with `A` form a group whose rank is the dimension of the centralizer. -/
theorem exists_centralizer [Λ.IsLattice ℚ] {A : Matrix ι ι ℚ} {r : Submodule ℤ (Matrix ι ι ℚ)}
    (hr : ∀ X, X ∈ r ↔ X ∈ nn Λ Λ ∧ X * A = A * X) : ∃ C : Submodule ℚ (Module.End ℚ (ι → ℚ)),
      (∀ f, f ∈ C ↔ f * toLinAlgEquiv' A = toLinAlgEquiv' A * f) ∧ Module.finrank ℚ C = Module.finrank ℤ r := by
  have : Module.Finite ℤ r := .iff_fg.2 ((Submodule.IsLattice.fg (A := ℚ)).of_le fun X h => ((hr X).1 h).1)
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  refine ⟨_, toLinAlgEquiv'.surjective.forall.2 fun Y => ?_,
    (toLinAlgEquiv'.toLinearEquiv.finrank_map_eq _).trans (Submodule.finrank_span_eq_finrank ℚ r)⟩
  rw [← map_mul, ← map_mul, toLinAlgEquiv'.injective.eq_iff]
  refine toLinAlgEquiv'.injective.mem_set_image.trans ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem X h => exact ((hr X).1 h).2
    | zero => simp
    | add _ _ _ _ h h' => rw [add_mul, mul_add, h, h']
    | smul _ _ _ h => rw [smul_mul_assoc, mul_smul_comm, h]
  · obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (nn Λ Λ : Set _) Y
      (by rw [Submodule.IsLattice.span_eq_top]; trivial)
    have multiple := Submodule.subset_span (R := ℚ) ((hr ((c : ℤ) • Y)).2
      ⟨(Submodule.span_eq _).le hc, by rw [smul_mul_assoc, mul_smul_comm, h]⟩)
    rwa [← Int.cast_smul_eq_zsmul ℚ, SetLike.mem_coe, Submodule.smul_mem_iff _ (by simp)] at multiple

theorem filt_even {i} (hi : i < s) : filt π π' s V V' G (2 * i) = osum (V i) (V' i) := by
  have lt : 2 * i < 2 * s := by omega
  simp [filt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]

theorem filt_odd {i} (hi : i < s) : filt π π' s V V' G (2 * i + 1) = G i := by
  have lt : 2 * i + 1 < 2 * s := by omega
  have half : (2 * i + 1) / 2 = i := by omega
  simp [filt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, half]

theorem filt_add (hs : 1 ≤ s) (i : ℕ) : filt π π' s V V' G (i + 2 * s) = act (diag π π') (filt π π' s V V' G i) := by
  rw [filt, filt, Nat.add_div_right _ (by omega), Nat.add_mod_right, Nat.add_mul_mod_self_left, pow_succ', act_mul]

end QL.Exchange

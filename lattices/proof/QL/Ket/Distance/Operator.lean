/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Measure.Born

/-! # The distance of operators (P01 Convention A.9, Distances)

The distance is taken in the operator norm. It does not grow when an operator is placed among further registers; up to a
global phase, the errors of operators that are applied one after the other add up, and close operators lead to close
distributions of the outcome. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C A' B' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [DecidableEq A]
  [DecidableEq A'] {M : Matrix B A ℂ} {r : ℝ}

/-! ## The operator norm -/

namespace Ket

theorem knorm_le_of_norm_le (h : ‖M‖ ≤ r) (φ : A → ℂ) : knorm (M *ᵥ φ) ≤ r * knorm φ :=
  (norm_toLp φ ▸ norm_toLp (M *ᵥ φ) ▸ l2_opNorm_mulVec M (WithLp.toLp 2 φ) :).trans
    (mul_le_mul_of_nonneg_right h (knorm_nonneg φ))

theorem norm_le_iff_knorm (hr : 0 ≤ r) : ‖M‖ ≤ r ↔ ∀ φ, knorm (M *ᵥ φ) ≤ r * knorm φ :=
  ⟨knorm_le_of_norm_le, fun h => ContinuousLinearMap.opNorm_le_bound _ hr fun φ =>
    (norm_toLp _).trans_le ((h φ.ofLp).trans_eq (congrArg _ (norm_toLp _).symm))⟩

theorem norm_isometry_mul_le [DecidableEq B] {U : Matrix C B ℂ} (hU : Uᴴ * U = 1) (M : Matrix B A ℂ) :
    ‖U * M‖ ≤ ‖M‖ := (norm_le_iff_knorm (norm_nonneg M)).2 fun φ => by
  rw [← mulVec_mulVec, knorm_mulVec_of_isometry _ hU]
  exact knorm_le_of_norm_le le_rfl φ

theorem norm_mul_isometry_le {V : Matrix A A' ℂ} (hV : Vᴴ * V = 1) (M : Matrix B A ℂ) : ‖M * V‖ ≤ ‖M‖ :=
  (norm_le_iff_knorm (norm_nonneg M)).2 fun φ => by
    rw [← mulVec_mulVec, ← knorm_mulVec_of_isometry _ hV φ]
    exact knorm_le_of_norm_le le_rfl _

theorem norm_submatrix_le (M : Matrix B A ℂ) {f : B' → B} {g : A' → A} (hf : f.Injective) (hg : g.Injective) :
    ‖M.submatrix f g‖ ≤ ‖M‖ := by
  classical
  have columns {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] [DecidableEq A] [DecidableEq A'] (M : Matrix B A ℂ)
      {g : A' → A} (hg : g.Injective) : ‖M.submatrix id g‖ ≤ ‖M‖ :=
    (congrArg _ (Matrix.ext fun _ _ => mul_funMatrix_apply ..)).ge.trans
      (norm_mul_isometry_le (funMatrix_isometry hg) M)
  exact (l2_opNorm_conjTranspose _).ge.trans ((columns (M.submatrix id g)ᴴ hf).trans
    ((l2_opNorm_conjTranspose _).trans_le (columns M hg)))

theorem norm_submatrix_sub_le {U V : Matrix B A ℂ} (h : ‖U - V‖ ≤ r) {f : B' → B} {g : A' → A} (hf : f.Injective)
    (hg : g.Injective) : ‖U.submatrix f g - V.submatrix f g‖ ≤ r :=
  (norm_submatrix_le (U - V) hf hg).trans h

theorem norm_ctl_le [DecidableEq C] {M : C → Matrix B A ℂ} (hr : 0 ≤ r) (h : ∀ c, ‖M c‖ ≤ r) : ‖ctl M‖ ≤ r :=
  (norm_le_iff_knorm hr).2 fun φ => knorm_le_of_slices hr fun c => by
    simpa only [ctl_mulVec] using knorm_le_of_norm_le (h c) fun a => φ (c, a)

theorem norm_ctl_sub_le [DecidableEq C] {U V : C → Matrix B A ℂ} (hr : 0 ≤ r) (h : ∀ c, ‖U c - V c‖ ≤ r) :
    ‖ctl U - ctl V‖ ≤ r := by
  convert norm_ctl_le hr h
  ext x y
  by_cases same : x.1 = y.1 <;> simp [ctl, same]

theorem norm_kronecker_one_le [DecidableEq C] (M : Matrix B A ℂ) : ‖M ⊗ₖ (1 : Matrix C C ℂ)‖ ≤ ‖M‖ :=
  ctl_const_swap (A := C) M ▸ (norm_submatrix_le _ Prod.swap_injective Prod.swap_injective).trans
    (norm_ctl_le (norm_nonneg M) fun _ => le_rfl)

end Ket

/-! ## Up to a global phase -/

/-- `U` is at distance at most `ε` from a global phase shift of `V`. -/
@[expose] def NearUpToPhase (ε : ℝ) (U V : Matrix B A ℂ) : Prop := ∃ c : ℂ, ‖c‖ = 1 ∧ ‖U - c • V‖ ≤ ε

namespace NearUpToPhase

variable {U V : Matrix B A ℂ} {ε ε' : ℝ}

theorem refl (hε : 0 ≤ ε) : NearUpToPhase ε U U := ⟨1, norm_one, by simpa⟩

theorem nonneg (h : NearUpToPhase ε U V) : 0 ≤ ε := h.elim fun _ h => (norm_nonneg _).trans h.2

theorem mono (h : NearUpToPhase ε U V) (le : ε ≤ ε') : NearUpToPhase ε' U V := h.imp fun _ => .imp_right (·.trans le)

theorem symm (h : NearUpToPhase ε U V) : NearUpToPhase ε V U := by
  obtain ⟨c, unit, near⟩ := h
  have inverse : star c * c = 1 := by simp [Complex.conj_mul', unit]
  have flipped : V - star c • U = -star c • (U - c • V) := by
    rw [smul_sub, smul_smul, neg_mul, inverse]
    module
  exact ⟨star c, by simpa, by rwa [flipped, norm_smul, norm_neg, norm_star, unit, one_mul]⟩

theorem adj [DecidableEq B] (h : NearUpToPhase ε U V) : NearUpToPhase ε Uᴴ Vᴴ :=
  have ⟨c, unit, near⟩ := h
  ⟨star c, by simpa, by rwa [← conjTranspose_smul, ← conjTranspose_sub, l2_opNorm_conjTranspose]⟩

/-- A linear map of operators that does not increase the norm keeps the distance. -/
theorem map (h : NearUpToPhase ε U V) (F : Matrix B A ℂ → Matrix B' A' ℂ) (linear : IsLinearMap ℂ F)
    (le : ∀ M, ‖F M‖ ≤ ‖M‖) : NearUpToPhase ε (F U) (F V) :=
  h.imp fun _ => .imp_right fun near => by
    rw [← linear.map_smul, ← linear.map_sub]
    exact (le _).trans near

theorem submatrix (h : NearUpToPhase ε U V) {f : B' → B} {g : A' → A} (hf : f.Injective) (hg : g.Injective) :
    NearUpToPhase ε (U.submatrix f g) (V.submatrix f g) :=
  h.map (·.submatrix f g) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (norm_submatrix_le · hf hg)

theorem submatrix_iff (e : B' ≃ B) (e' : A' ≃ A) :
    NearUpToPhase ε (U.submatrix e e') (V.submatrix e e') ↔ NearUpToPhase ε U V :=
  ⟨fun h => by simpa using h.submatrix e.symm.injective e'.symm.injective, (·.submatrix e.injective e'.injective)⟩

theorem kronecker_one [DecidableEq C] (h : NearUpToPhase ε U V) :
    NearUpToPhase ε (U ⊗ₖ (1 : Matrix C C ℂ)) (V ⊗ₖ 1) :=
  h.map (· ⊗ₖ 1) ⟨fun _ _ => add_kronecker .., fun _ _ => smul_kronecker ..⟩ norm_kronecker_one_le

theorem kronecker_one_iff [DecidableEq C] [Nonempty C] :
    NearUpToPhase ε (U ⊗ₖ (1 : Matrix C C ℂ)) (V ⊗ₖ 1) ↔ NearUpToPhase ε U V := by
  inhabit C
  have block (M : Matrix B A ℂ) : (M ⊗ₖ (1 : Matrix C C ℂ)).submatrix (·, default) (·, default) = M :=
    Matrix.ext fun _ _ => by simp
  exact ⟨fun h => block U ▸ block V ▸ h.submatrix (Prod.mk_left_injective _) (Prod.mk_left_injective _), kronecker_one⟩

theorem lift {U V : Matrix A' A' ℂ} (h : NearUpToPhase ε U V) (L : Lens A A') :
    NearUpToPhase ε (L.lift U) (L.lift V) := by
  refine h.map L.lift ⟨fun _ _ => ?_, fun _ _ => ?_⟩ L.opNorm_lift_le
  all_goals
    ext
    simp only [Lens.lift_apply, Matrix.add_apply, Matrix.smul_apply]
    split <;> simp

theorem isometry_mul [DecidableEq B] (h : NearUpToPhase ε U V) {W : Matrix C B ℂ} (hW : Wᴴ * W = 1) :
    NearUpToPhase ε (W * U) (W * V) :=
  h.map (W * ·) ⟨Matrix.mul_add W, fun _ _ => Matrix.mul_smul ..⟩ (norm_isometry_mul_le hW)

theorem mul_isometry (h : NearUpToPhase ε U V) {W : Matrix A A' ℂ} (hW : Wᴴ * W = 1) :
    NearUpToPhase ε (U * W) (V * W) :=
  h.map (· * W) ⟨fun _ _ => Matrix.add_mul .., fun _ _ => Matrix.smul_mul ..⟩ (norm_mul_isometry_le hW)

theorem trans {W : Matrix B A ℂ} (h : NearUpToPhase ε U V) (h' : NearUpToPhase ε' V W) :
    NearUpToPhase (ε + ε') U W := by
  obtain ⟨c, unit, near⟩ := h
  obtain ⟨c', unit', near'⟩ := h'
  refine ⟨c * c', by simp [unit, unit'], (norm_sub_le_norm_sub_add_norm_sub _ (c • V) _).trans (add_le_add near ?_)⟩
  rwa [mul_smul, ← smul_sub, norm_smul, unit, one_mul]

/-- One step of a hybrid argument: the errors add up. -/
theorem mul [DecidableEq B] {U' V' : Matrix C B ℂ} (h : NearUpToPhase ε U V) (h' : NearUpToPhase ε' U' V')
    (hU' : U'ᴴ * U' = 1) (hV : Vᴴ * V = 1) : NearUpToPhase (ε + ε') (U' * U) (V' * V) :=
  (h.isometry_mul hU').trans (h'.mul_isometry hV)

/-- The factors of a product are replaced one at a time. -/
theorem wordProd {X : Type} {l : List X} {U V : X → Matrix A A ℂ} {err : X → ℝ}
    (h : ∀ x ∈ l, IsUnitary (U x) ∧ IsUnitary (V x) ∧ NearUpToPhase (err x) (U x) (V x)) :
    NearUpToPhase (l.map err).sum (wordProd U l) (wordProd V l) := by
  induction l with
  | nil => exact .refl le_rfl
  | cons x l ih =>
    obtain ⟨⟨-, unitary, first⟩, rest⟩ := List.forall_mem_cons.1 h
    simpa [QL.wordProd] using first.mul (ih rest) (IsUnitary.wordProd fun y hy => (rest y hy).1) unitary

/-- Close operators lead to close distributions of the outcome. -/
theorem tv_born_le [Nonempty B] (h : NearUpToPhase ε U V) {ψ : A → ℂ} (unit : nsq ψ = 1) (hU : nsq (U *ᵥ ψ) = 1)
    (hV : nsq (V *ᵥ ψ) = 1) : (born (U *ᵥ ψ)).totalVariation (born (V *ᵥ ψ)) ≤ ε := by
  obtain ⟨c, phase, near⟩ := h
  have close := knorm_le_of_norm_le near ψ
  rw [sub_mulVec, smul_mulVec, knorm_eq_sqrt ψ, unit, Real.sqrt_one, mul_one] at close
  rw [← born_smul hV phase]
  exact (Ket.tv_born_le hU (by simp [nsq_smul, phase, hV])).trans close

end NearUpToPhase

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Lens
public import CryptoDefs.Foundations
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Star.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Kets and their norm -/

namespace Crypto.Quantum

open Finset Matrix

/-- Kets on `n` qubits: an amplitude per basis word. -/
public abbrev Ket (n : ℕ) : Type := BitVec n → ℂ

/-- The density operator `|v⟩⟨v|`. -/
@[expose] public noncomputable def proj {n : ℕ} (v : Ket n) : QState n := vecMulVec v (star v)

/-- The state `|0…0⟩`. -/
public abbrev Ket.zero (n : ℕ) : Ket n := Pi.single 0 1

/-- Conjugating `|v⟩⟨v|` by `K` gives `|Kv⟩⟨Kv|`. -/
public theorem conj_proj {n n' : ℕ} (K : Matrix (BitVec n') (BitVec n) ℂ) (v : Ket n) :
    K * proj v * Kᴴ = proj (K *ᵥ v) := by
  rw [proj, proj, star_mulVec, mul_vecMulVec, vecMulVec_mul]

/-- A basis state is the density operator of the basis ket. -/
public theorem proj_single {W : ℕ} (x : BitVec W) : proj (Pi.single x 1 : Ket W) = QState.basis x := by
  ext y y'
  simp only [proj, vecMulVec_apply, Pi.star_apply, Pi.single_apply, QState.basis, Matrix.of_apply]
  by_cases hy : y = x <;> by_cases hy' : y' = x <;> simp [hy, hy']

public theorem _root_.Crypto.QState.trace_basis_zero (w : ℕ) : (QState.basis 0#w).trace = 1 := by
  simp [QState.basis, trace]

/-! ## The squared norm -/

/-- Squared ℓ² norm (of any finitely indexed amplitude vector; a ket is the case `ι = BitVec n`). -/
@[expose] public noncomputable def nsq {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ z, ‖v z‖ ^ 2

variable {ι : Type} [Fintype ι]

public theorem nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := sum_nonneg fun _ _ => sq_nonneg _

public theorem nsq_zero : nsq (0 : ι → ℂ) = 0 := by simp [nsq]

/-- A basis ket has unit weight. -/
public theorem nsq_pi_single {n : ℕ} (x : BitVec n) : nsq (Pi.single x 1 : Ket n) = 1 := by
  rw [nsq, Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

public theorem nsq_smul (c : ℂ) (v : ι → ℂ) : nsq (c • v) = ‖c‖ ^ 2 * nsq v := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

public theorem nsq_neg (v : ι → ℂ) : nsq (-v) = nsq v := by simp [nsq]

/-- `nsq` as the real part of the self inner product. -/
public theorem nsq_eq_re_dot (v : ι → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- `‖v + w‖² = ‖v‖² + ‖w‖² + 2·Re⟨v, w⟩`. -/
public theorem nsq_add (v w : ι → ℂ) : nsq (v + w) = nsq v + nsq w + 2 * (star v ⬝ᵥ w).re := by
  simp only [nsq_eq_re_dot, star_add, add_dotProduct, dotProduct_add, Complex.add_re]
  rw [star_dotProduct w v, Complex.star_def, Complex.conj_re]
  ring

/-- The probability of the outcome `z`. -/
public theorem _root_.Crypto.Lens.nsq_lift_single {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (L : Lens A B) (z : B) (ψ : A → ℂ) : nsq (L.lift (single z z 1) *ᵥ ψ) = ∑ a with L.get a = z, ‖ψ a‖ ^ 2 := by
  rw [← diagonal_single, L.lift_diagonal, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal, Pi.single_apply]; split <;> simp

/-- The mean of `g` after an operator on a part is applied to a basis state. -/
public theorem _root_.Crypto.Lens.sum_lift_single {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (L : Lens A B) (U : Matrix B B ℂ) (a : A) (g : A → ℝ) :
    ∑ a', ‖(L.lift U *ᵥ Pi.single a 1) a'‖ ^ 2 * g a' =
      ∑ b, ‖(U *ᵥ Pi.single (L.get a) 1) b‖ ^ 2 * g (L.put a b) := by
  refine (Finset.sum_of_injOn (L.put a) (L.put_injective a).injOn (by simp) (fun a' _ h => ?_) fun b _ => ?_).symm
  · have : a' ≠ L.put a (L.get a') := fun e => h ⟨_, by simp, e.symm⟩
    simp [Lens.lift_apply, this]
  · simp [Lens.lift_apply]

/-! ## The norm -/

/-- The ℓ² norm. -/
@[expose] public noncomputable def knorm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := √(nsq v)

public theorem knorm_nonneg (v : ι → ℂ) : 0 ≤ knorm v := Real.sqrt_nonneg _

public theorem nsq_eq_sq_knorm (v : ι → ℂ) : nsq v = knorm v ^ 2 := (Real.sq_sqrt (nsq_nonneg v)).symm

public theorem knorm_eq_sqrt (v : ι → ℂ) : knorm v = √(nsq v) := rfl

@[simp] public theorem knorm_zero : knorm (0 : ι → ℂ) = 0 := by simp [knorm, nsq]

public theorem knorm_neg (v : ι → ℂ) : knorm (-v) = knorm v := by simp [knorm, nsq]

public theorem knorm_comp_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (ψ : B → ℂ) :
    knorm (ψ ∘ e) = knorm ψ :=
  congrArg _ (e.sum_comp fun x => ‖ψ x‖ ^ 2)

theorem knorm_eq_norm (v : ι → ℂ) : knorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ :=
  (EuclideanSpace.norm_eq _).symm

public theorem knorm_add_le (v w : ι → ℂ) : knorm (v + w) ≤ knorm v + knorm w := by
  simp only [knorm_eq_norm]; exact norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

public theorem knorm_sub_le (u v w : ι → ℂ) : knorm (u - w) ≤ knorm (u - v) + knorm (v - w) := by
  simpa using knorm_add_le (u - v) (v - w)

/-- Cauchy–Schwarz. -/
public theorem norm_dot_le (a w : ι → ℂ) : ‖star a ⬝ᵥ w‖ ≤ knorm a * knorm w := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)
  simpa [knorm_eq_norm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this

public theorem re_dot_le (v w : ι → ℂ) : |(star v ⬝ᵥ w).re| ≤ knorm v * knorm w :=
  (Complex.abs_re_le_norm _).trans (norm_dot_le v w)

/-! ## Isometries -/

/-- An isometry keeps the squared norm … -/
public theorem nsq_mulVec_of_isometry {κ : Type} [Fintype κ] [DecidableEq ι] (M : Matrix κ ι ℂ) (hM : Mᴴ * M = 1)
    (v : ι → ℂ) : nsq (M *ᵥ v) = nsq v := by
  rw [nsq_eq_re_dot, nsq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

/-- … and the norm. -/
public theorem knorm_mulVec_of_isometry {κ : Type} [Fintype κ] [DecidableEq ι] (M : Matrix κ ι ℂ) (hM : Mᴴ * M = 1)
    (v : ι → ℂ) : knorm (M *ᵥ v) = knorm v := by
  rw [knorm_eq_sqrt, knorm_eq_sqrt, nsq_mulVec_of_isometry M hM]

/-- The adjoint of an isometry is a contraction. -/
public theorem nsq_conjTranspose_mulVec_le {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ) (hM : Mᴴ * M = 1)
    (v : ι → ℂ) : nsq (Mᴴ *ᵥ v) ≤ nsq v := by
  have h := norm_dot_le (M *ᵥ Mᴴ *ᵥ v) v
  rw [knorm_mulVec_of_isometry M hM, star_mulVec, ← dotProduct_mulVec] at h
  have h' := (nsq_eq_re_dot _).trans_le ((Complex.re_le_norm _).trans h)
  rw [nsq_eq_sq_knorm] at h' ⊢
  rw [nsq_eq_sq_knorm]
  nlinarith [knorm_nonneg (Mᴴ *ᵥ v), knorm_nonneg v, sq_nonneg (knorm (Mᴴ *ᵥ v) - knorm v)]

/-- Isometries that agree off the `bad` basis states differ by at most twice the norm of the bad part. -/
public theorem knorm_sub_mulVec_le {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] {U V : Matrix B A ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) {bad : A → Prop} [DecidablePred bad] (same : ∀ a, ¬bad a → ∀ b, U b a = V b a)
    (ψ : A → ℂ) : knorm ((U - V) *ᵥ ψ) ≤ 2 * knorm fun a => if bad a then ψ a else 0 := by
  have part : (U - V) *ᵥ ψ = (U - V) *ᵥ fun a => if bad a then ψ a else 0 :=
    funext fun b => Finset.sum_congr rfl fun a _ => by by_cases h : bad a <;> simp [same a, h]
  rw [part, sub_mulVec, sub_eq_add_neg, two_mul]
  refine (knorm_add_le ..).trans_eq ?_
  rw [knorm_neg, knorm_mulVec_of_isometry _ hU, knorm_mulVec_of_isometry _ hV]

/-- Two one-to-one maps move a state by at most twice the norm of its part where they differ. -/
public theorem knorm_funMatrix_sub_le {A : Type} [Fintype A] [DecidableEq A] {π τ : A → A} (hπ : π.Injective)
    (hτ : τ.Injective) {bad : A → Prop} [DecidablePred bad] (same : ∀ u, ¬bad u → π u = τ u) (φ : A → ℂ) :
    knorm ((funMatrix π - funMatrix τ) *ᵥ φ) ≤ 2 * knorm fun u => if bad u then φ u else 0 :=
  knorm_sub_mulVec_le (funMatrix_isometry hπ) (funMatrix_isometry hτ)
    (fun u h _ => by simp only [funMatrix_apply, same u h]) φ

end Crypto.Quantum

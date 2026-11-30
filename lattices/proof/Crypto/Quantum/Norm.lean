/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Kraus
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The operator norm: errors of operators are kept by placement -/

namespace Crypto

open Matrix Quantum Crypto.Comp
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {w : ℕ} {ε : ℝ}

omit [DecidableEq A] in
public theorem Quantum.norm_toLp (ψ : A → ℂ) : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ A)‖ = knorm ψ :=
  EuclideanSpace.norm_eq _

public theorem Quantum.knorm_mulVec_le (U : Matrix A A ℂ) (ψ : A → ℂ) : knorm (U *ᵥ ψ) ≤ ‖U‖ * knorm ψ :=
  norm_toLp ψ ▸ norm_toLp (U *ᵥ ψ) ▸ l2_opNorm_mulVec U (WithLp.toLp 2 ψ)

public theorem Quantum.opNorm_le {U : Matrix A A ℂ} (hε : 0 ≤ ε) (h : ∀ ψ, knorm (U *ᵥ ψ) ≤ ε * knorm ψ) :
    ‖U‖ ≤ ε :=
  ContinuousLinearMap.opNorm_le_bound _ hε fun ψ =>
    (norm_toLp _).trans_le ((h ψ.ofLp).trans_eq (congrArg _ (norm_toLp _).symm))

public theorem Lens.opNorm_lift_le (L : Lens A B) (U : Matrix B B ℂ) : ‖L.lift U‖ ≤ ‖U‖ := by
  have fibres (ψ : A → ℂ) : ∑ a, nsq (fun b => ψ (L.put a b)) = Fintype.card B * nsq ψ := by
    have inv : Function.Involutive fun p : A × B => (L.put p.1 p.2, L.get p.1) := fun _ => by simp
    simp only [nsq, ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp inv.toPerm]
    simp [Fintype.sum_prod_type, Finset.mul_sum]
  refine opNorm_le (norm_nonneg _) fun ψ => ?_
  cases isEmpty_or_nonempty A
  · simp [knorm_eq_sqrt, nsq]
  have : Nonempty B := ‹Nonempty A›.map L.get
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (norm_nonneg _) (knorm_nonneg _))).2
  refine le_of_mul_le_mul_left (a := (Fintype.card B : ℝ)) ?_ (by simpa using Fintype.card_pos)
  rw [mul_pow, ← nsq_eq_sq_knorm, ← nsq_eq_sq_knorm, mul_left_comm, ← fibres, ← fibres, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [lift_mulVec, put_put, get_put, nsq_eq_sq_knorm, ← mul_pow]
  exact pow_le_pow_left₀ (knorm_nonneg _) (knorm_mulVec_le ..) 2

/-- The distance of `V` from `U` on new qubits is kept by placement. -/
public theorem Quantum.knorm_onWires_extendK {m top : ℕ} {V : Matrix (BitVec (w + m)) (BitVec (w + m)) ℂ}
    {U : Matrix (BitVec w) (BitVec w) ℂ} (hε : 0 ≤ ε)
    (close : ∀ ψ, knorm ((V * extendK w m - extendK w m * U) *ᵥ ψ) ≤ ε * knorm ψ) {ρ : ℕ → ℕ}
    (hρ : IsPlacement w top ρ) (ψ : Ket top) :
    knorm (onWires V (fun j => ρ j) (top + m) *ᵥ extendK top m *ᵥ ψ -
      extendK top m *ᵥ onWires U (fun j => ρ j) top *ᵥ ψ) ≤ ε * knorm ψ := by
  have back (X : Matrix (BitVec (w + m)) (BitVec w) ℂ) : X * (extendK w m)ᴴ * extendK w m = X := by
    rw [Matrix.mul_assoc, extendK_isometry, Matrix.mul_one]
  have placed (X) : onWires (extendK w m * X * (extendK w m)ᴴ) (fun j => ρ j) (top + m) * extendK top m =
      extendK top m * onWires X (fun j => ρ j) top := by
    have := back (extendK w m * X)
    simp only [extendK] at this ⊢
    exact onWires_mul_glue hρ this
  have small : ‖(V * extendK w m - extendK w m * U) * (extendK w m)ᴴ‖ ≤ ε := opNorm_le hε fun φ => by
    rw [← mulVec_mulVec]
    exact (close _).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (nsq_conjTranspose_mulVec_le _ (extendK_isometry ..) φ)) hε)
  have keep := placed 1
  rw [onWires_one, Matrix.mul_one, Matrix.mul_one] at keep
  rw [mulVec_mulVec, mulVec_mulVec, ← placed, ← congrArg (onWires V _ _ * ·) keep, ← Matrix.mul_assoc, ← onWires_mul,
    ← sub_mulVec, ← Matrix.sub_mul, ← mulVec_mulVec, onWires_placement (hρ.add m), onWires_placement (hρ.add m),
    ← Lens.lift_sub, ← Matrix.mul_assoc, ← Matrix.sub_mul, ← knorm_mulVec_of_isometry _ (extendK_isometry top m) ψ]
  exact (knorm_mulVec_le ..).trans
    (mul_le_mul_of_nonneg_right ((Lens.opNorm_lift_le ..).trans small) (knorm_nonneg _))

end Crypto

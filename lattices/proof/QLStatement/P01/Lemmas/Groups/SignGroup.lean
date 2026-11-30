/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Group
public import Mathlib.Algebra.Group.MinimalAxioms

/-! TRUSTED; no machine here. Paper 1, Section 2.2: `Γ` is a group; the sets `Γ_i` and `H`. -/

public section

namespace QL.Sieve.Gamma

open Matrix

variable {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {k : ℕ}

/-- The inverse of `1 + 2X` is `∑ i < κ, (-2X)^i`. -/
instance instInv : Inv (Gamma G k) :=
  ⟨fun x => ⟨-((∑ n ∈ Finset.range k, (-(2 • (x.mat * G.map Int.cast))) ^ n) * x.mat)⟩⟩

theorem mul_mat (x y : Gamma G k) : (x * y).mat = x.mat + y.mat + 2 • (x.mat * G.map Int.cast * y.mat) := rfl

private theorem inv_mul_mat (x : Gamma G k) : (x⁻¹ * x).mat = 0 := by
  set a : Matrix _ _ (ZMod (2 ^ k)) := -(2 • (x.mat * G.map Int.cast)) with ha
  have power : a ^ k = 0 := by
    rw [ha, neg_pow, _root_.smul_pow, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ k)), ZMod.natCast_self, zero_smul, mul_zero]
  calc _ = x.mat - (∑ n ∈ Finset.range k, a ^ n) * (1 - a) * x.mat := by
        rw [mul_mat, show x⁻¹.mat = -((∑ n ∈ Finset.range k, a ^ n) * x.mat) from rfl]
        generalize ∑ n ∈ Finset.range k, a ^ n = s
        rw [ha]
        noncomm_ring
    _ = 0 := by rw [geom_sum_mul_neg, power, sub_zero, one_mul, sub_self]

/-- Lemma 2.5 (b): `Γ` is a group with neutral element `0`, for every `κ`. -/
instance : Group (Gamma G k) := .ofLeftAxioms (fun x y z => Gamma.ext (by simp only [mul_mat]; noncomm_ring))
  (fun x => Gamma.ext (by simp [mul_mat, show (1 : Gamma G k).mat = 0 from rfl]))
  fun x => Gamma.ext (by exact inv_mul_mat x)

variable (G k) in
/-- The class of an integer matrix. -/
@[expose] def ofInt (x : Matrix (Fin r) (Fin r) ℤ) : Gamma G k := ⟨x.map Int.cast⟩

variable (G k) in
/-- Definition 2.4: `Γ_i`, the `x ≡ 0` modulo `2^i`. -/
@[expose] def multiples (i : ℕ) : Set (Gamma G k) := {x | ∃ e, x.mat = 2 ^ i • e}

variable (G k) in
/-- Definition 2.4: `H`, the classes of the matrices of `-p` for `p ∈ 𝔅(J)`. The map with the matrix `x` is `x * G`. For
a Gram matrix this is `P01.hiddenSubgroup` (`hiddenSubgroup_iff`). -/
@[expose] def signs : Set (Gamma G k) := {g | ∃ x, -(x * G) ∈ BB G ∧ g = ofInt G k x}

end QL.Sieve.Gamma

namespace QL.Sieve

open Matrix Pair

variable {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (κ : ℕ)

/-- `J^♯ / 2^κ J`, in the coordinates of the dual basis (`classes_spec`). -/
abbrev Classes : Type := (Fin r → ℤ) ⧸ LinearMap.range ((2 : ℤ) ^ κ • G).mulVecLin

variable {G κ} in
/-- The map `h` induces the automorphism `γ` of `J^♯ / 2^κ J`. -/
@[expose] def InducedBy (γ : Classes G κ ≃ₗ[ℤ] Classes G κ) (h : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∀ n n', ofDual G n' = ratM h *ᵥ ofDual G n → γ (Submodule.Quotient.mk n) = Submodule.Quotient.mk n'

variable {G κ} in
/-- An isometry of `J` induces `γ`. -/
@[expose] def IsInduced (γ : Classes G κ ≃ₗ[ℤ] Classes G κ) : Prop := ∃ h, hᵀ * G * h = G ∧ InducedBy γ h

end QL.Sieve

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Low
import QL.P01.Data.Input.Place
import QL.P01.Data.Poly.Mod
public import QL.Data.Algebra.RealSubfield
import QL.P01.Data.Input.Entries
public import QL.LinAlg.Field.Proj

/-! # Heights along a formula, over the fields `E_N` -/

public section

namespace QL

open Matrix

variable {Γ : Ctx} {J K : Γ.ι → Type}

theorem LowOn.en_roundInt {k : Γ.ι → ℕ} {S : ∀ i, EN (k i) → Prop} (hk : PBd Γ fun i => 2 ^ k i) (h : LowOn Γ S) :
    LowOn Γ fun i x => ∃ y, S i y ∧ x = roundInt y := by
  obtain ⟨m, hm, ht⟩ := h
  refine ⟨_, (hm.add hk).add (.const 1), fun i => ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(isIntegral_natCast 1).mul (isIntegral_roundInt _), house_le_iff_place.2 fun v => ?_⟩
  have size : |v y| ≤ 2 ^ (m i + 2 ^ k i) :=
    ((ht i).abs_le hy v).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..))
  have error : |v y - v (roundInt y)| ≤ 2 ^ (m i + 2 ^ k i) := (abs_sub_roundInt_le _ v).trans
    (pow_le_pow_right₀ one_le_two (Nat.lt_two_pow_self.le.trans (Nat.le_add_left ..)))
  push_cast
  linarith [abs_sub_abs_le_abs_sub (v (roundInt y)) (v y), abs_sub_comm (v y) (v (roundInt y)),
    pow_succ (2 : ℝ) (m i + 2 ^ k i)]

variable {k : Γ.ι → ℕ}

/-! ## Elements -/

namespace LowElt

@[poly] theorem en_roundInt {x : ∀ i, EN (k i)} (hk : PBd Γ fun i => 2 ^ k i) (hx : LowElt Γ x) :
    LowElt Γ fun i => roundInt (x i) := (LowOn.en_roundInt hk hx).mono fun _ _ e => ⟨_, rfl, e⟩

@[poly] theorem en_inv {x : ∀ i, EN (k i)} (hk : PBd Γ fun i => 2 ^ k i) (hx : LowElt Γ x) :
    LowElt Γ fun i => (x i)⁻¹ :=
  have ⟨_, hm, ht⟩ := hx
  ⟨_, by poly, fun i => (ht i).en_inv⟩

@[poly] theorem en_div {x y : ∀ i, EN (k i)} (hk : PBd Γ fun i => 2 ^ k i) (hx : LowElt Γ x) (hy : LowElt Γ y) :
    LowElt Γ fun i => x i / y i := by simpa only [div_eq_mul_inv] using hx.mul (hy.en_inv hk)

end LowElt

/-! ## Matrices -/

namespace Low

/-- Cramer's rule: the height of the minors is linear in the size of the matrix. -/
@[poly] theorem en_inv [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
    {Q : ∀ i, Matrix (J i) (J i) (EN (k i))} (hk : PBd Γ fun i => 2 ^ k i) (hQ : Poly Γ Q) :
    Low Γ fun i => (Q i)⁻¹ := by
  have minors : LowOn Γ fun i => IsMinor (Q i) := ⟨_, (PBd.const 2).mul hQ.leafCount, fun i => .minors (Q i)⟩
  have det : LowElt Γ fun i => (Q i).det := minors.mono fun _ _ e => e ▸ .of_patched fun _ _ => .inl rfl
  have adjugate : Low Γ fun i => (Q i).adjugate := ⟨_, (PBd.const 2).mul hQ.leafCount, fun i => .adjugate (Q i)⟩
  simpa only [inv_def, Ring.inverse_eq_inv'] using matrix_smul (det.en_inv hk) adjugate

variable [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [∀ i, Enumeration (J i)]

/-- The projector onto the kernel is `1 - projOf (span of the rows)`. -/
@[poly] theorem en_projOf_ker {A : ∀ i, Matrix (J i) (K i) (EN (k i))} (hk : PBd Γ fun i => 2 ^ k i)
    (hK : PBd Γ fun i => Fintype.card (K i)) (hA : Low Γ A) :
    Low Γ fun i => projOf (LinearMap.ker (A i).mulVecLin) :=
  hA.map (fun i _ ht => QL.projOf_ker (A i) ▸ ht.one_sub_projOf_span) fun _ => by poly

end Low

/-- A rational number in `E_N` is a multiple of the unit; no division in the field is needed. -/
@[poly high] theorem Poly.en_ratCast {q : Γ.ι → ℚ} (hk : PolyU Γ fun i => 2 ^ k i) (hq : Poly Γ q) :
    Poly Γ fun i => (q i : EN (k i)) :=
  (TableAlg.poly_smul hq (en_one hk)).congr fun _ => by rw [Rat.smul_def, mul_one]

end QL

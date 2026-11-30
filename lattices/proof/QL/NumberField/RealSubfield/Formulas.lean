/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.RealSubfield.Places
public import QL.NumberField.Order.House
public import QL.Num.App.Functions
public import QL.Comb.Enum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! # Explicit formulas for the coordinates and the places of `E_N` -/

public section

namespace QL

open NumberField Polynomial Real

variable {k : ℕ}

/-! ## Coordinates -/

/-- The normalized trace of `z^j + z^(-j)`. -/
@[expose] def trCheb (N : ℕ) (j : ℤ) : ℚ := if (4 * N : ℤ) ∣ j then 2 else if (2 * N : ℤ) ∣ j then -2 else 0

theorem tr_cheb_eq (j : ℤ) : tr (cheb k j) = trCheb (2 ^ k) j := by
  have multiple (t : ℤ) : cheb k (2 * 2 ^ k * t) = (t.negOnePow : ℤ) * 2 := by
    simpa [mul_comm, cheb_zero] using cheb_add_mul k 0 t
  unfold trCheb
  push_cast
  split_ifs with dvd_four dvd_two
  · obtain ⟨m, rfl⟩ := dvd_four
    rw [show 4 * 2 ^ k * m = 2 * 2 ^ k * (2 * m) by ring, multiple]
    simp [tr_two]
  · obtain ⟨m, rfl⟩ := dvd_two
    obtain ⟨m, rfl | rfl⟩ := m.even_or_odd'
    · exact (dvd_four ⟨m, by ring⟩).elim
    · rw [multiple]
      simp [tr_two, Int.negOnePow_succ]
  · exact tr_cheb k dvd_two

theorem theta_eq_smul (j : ℕ) : theta k j = (thetaSq j / 2 : ℚ) • cheb k j := by
  unfold theta thetaSq
  split
  · subst j
    simp [cheb_zero, Rat.smul_def]
  · simp

theorem coord_cheb (j : ℤ) (l : Fin (2 ^ k)) :
    coord (cheb k j) l = (trCheb (2 ^ k) (j + l) + trCheb (2 ^ k) (j - l)) / 2 := by
  rw [coord_eq_tr, theta_eq_smul, mul_smul_comm, map_smul, smul_eq_mul, cheb_mul, map_add, tr_cheb_eq, tr_cheb_eq]
  field_simp

theorem coord_theta_mul (a b : ℕ) (l : Fin (2 ^ k)) :
    coord (theta k a * theta k b) l =
      thetaSq a * thetaSq b / 4 * (coord (cheb k (a + b)) l + coord (cheb k (a - b)) l) := by
  simp only [theta_eq_smul, smul_mul_smul_comm, cheb_mul, coord_smul, coord_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  ring

theorem algebraMap_eq_sum (x : EN k) :
    algebraMap (EN k) (EN (k + 1)) x = ∑ j : Fin (2 ^ k), coord x j • theta (k + 1) (2 * j) := by
  conv_lhs => rw [← ofCoord_coord x, ofCoord]
  simp [map_sum, Rat.smul_def, algebraMap_theta]

/-! ## Places -/

/-- The place at which `θ_1` is `2 cos ((2 m + 1) π / (2 N))`. -/
@[expose] noncomputable def place (k : ℕ) (m : Fin (2 ^ k)) : Place (EN k) :=
  EN.lift k (2 * cos ((2 * m + 1) * π / (2 * 2 ^ k))) <| by
    rw [cN, Chebyshev.aeval_C, Chebyshev.C_two_mul_real_cos, mul_eq_zero, cos_eq_zero_iff]
    exact .inr ⟨m, by push_cast; field_simp⟩

theorem place_cheb (k : ℕ) (m : Fin (2 ^ k)) (j : ℤ) :
    place k m (cheb k j) = 2 * cos (j * ((2 * m + 1) * π / (2 * 2 ^ k))) := by
  rw [cheb_eq_aeval, ← Chebyshev.C_two_mul_real_cos, ← Chebyshev.aeval_C (R := ℤ)]
  exact (aeval_algHom_apply (place k m).toIntAlgHom ..).symm.trans (by simp [place, EN.lift_theta_one])

theorem bijective_place (k : ℕ) : Function.Bijective (place k) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun v => ?_, by simp [card_place]⟩
  obtain ⟨m, hm, e⟩ := exists_place_cheb k v
  exact ⟨⟨m, hm⟩, EN.hom_ext k (by rw [theta_of_ne k one_ne_zero, place_cheb, e])⟩

/-- The places, numbered. -/
@[expose] noncomputable def placeEquiv (k : ℕ) : Fin (2 ^ k) ≃ Place (EN k) := .ofBijective _ (bijective_place k)

theorem two_mul_cos_eq (v : Place (EN k)) (j : ℤ) :
    2 * cos (j * ((2 * ((placeEquiv k).symm v).1 + 1) * π / (2 * 2 ^ k : ℕ))) = v (cheb k j) := by
  obtain ⟨m, rfl⟩ := (placeEquiv _).surjective v
  rw [Equiv.symm_apply_apply]
  push_cast
  exact (place_cheb ..).symm

namespace HasApp

variable (v : Place (EN k))

noncomputable instance (priority := high) theta (j : ℕ) : HasApp (v (theta k j)) :=
  ofEq (x := if j = 0 then 1 else 2 * Real.cos ((j : ℤ) * ((2 * ((placeEquiv k).symm v).1 + 1) * π / (2 * 2 ^ k : ℕ))))
    (by rw [two_mul_cos_eq, QL.theta, apply_ite v, map_one])

noncomputable instance place (x : EN k) : HasApp (v x) := ofEq (map_eq_sum_coord v x).symm

end HasApp

end QL

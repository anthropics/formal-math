/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Uniform
import QL.Data.Height.Integer
public import QL.P01.Sampler.Shape
import QL.P01.Sampler.Gather

/-! # Sizes in the proofs of Propositions 7.3 to 7.5 and Lemma 9.6 (c) -/

public section

namespace QL.Sampler

/-- The coordinates of `M z` for `b(z, z) ≤ 1`. -/
theorem abs_coord_lt {m l : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) {k : Fin m → ℤ}
    (h : quad (ratM G) (fun i => (k i : ℚ) / 2 ^ l) ≤ 1) (i : Fin m) : |k i| * 2 < 2 ^ (l + m * leafCount G + 2) := by
  have inverse : (ratM G)⁻¹ i i ≤ 2 ^ (m * leafCount G) :=
    (le_of_abs_le (IntMatrix.abs_inv_le G i i)).trans (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left _ i.pos))
  have coordinate : |(k i : ℚ) / 2 ^ l| ≤ 2 ^ (m * leafCount G) := abs_le_of_sq_le_sq
    ((coord_sq_le_mul hG.map_intCast inverse (h.trans (one_le_pow₀ one_le_two))).trans_eq (sq _).symm) (by positivity)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ l), div_le_iff₀ (by positivity)] at coordinate
  rw [← Int.cast_lt (R := ℚ)]
  push_cast
  calc _ ≤ 2 ^ (m * leafCount G) * 2 ^ l * (2 : ℚ) := by gcongr
    _ < 2 ^ (m * leafCount G) * 2 ^ l * 2 ^ 2 := by gcongr; norm_num
    _ = _ := by ring

/-- The bit length of a short family of dual vectors. -/
theorem leafCount_short_le {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G)
    (hX : IsShortDual G X ((12 * m) ^ 2)) :
    leafCount X ≤ (4 * m + 14) * leafCount G := by
  have entry (j k) : leafCount (X j k) ≤ 2 * m + 13 + 2 * leafCount (G k) := by
    have diagonal := (le_abs_self _).trans (abs_le_of_leafCount (leafCount_apply_le (G k) k))
    have square := (sq_le_dualSq_mul hG (X j) k).trans
      (mul_le_mul (hX.short j) (Int.cast_le.2 diagonal) (Int.cast_nonneg hG.diag_pos.le) (by positivity))
    have rank : (m : ℤ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    refine (leafCount_int_le_of_le (k := m + 4 + leafCount (G k)) (abs_le_of_sq_le_sq ?_ (by positivity))).trans_eq
      (by ring)
    calc _ ≤ (12 * m : ℤ) ^ 2 * 2 ^ leafCount (G k) := by exact_mod_cast square
      _ ≤ (2 ^ 4 * 2 ^ m) ^ 2 * (2 ^ leafCount (G k)) ^ 2 := by
        gcongr
        exacts [by norm_num, Int.le_self_sq _]
      _ = _ := by ring
  have total := leafCount_matrix_le entry
  have rows : _ ≤ leafCount G := QL.sum_leafCount_le (δ := fun _ => Fin m → ℤ) G
  have shape := (leafCount_matrix G).ge.trans' (Nat.add_le_add_left (Nat.le_add_right ..) _)
  have cells := card_mul_card_le G
  rw [List.sum_map_mul_left, List.map_const', List.sum_replicate_nat, ← add_assoc, ← Enumeration.card,
    ← mul_assoc] at total
  grw [total, shape, rows, cells, Enumeration.card_fin]
  exact le_of_eq (by ring)

/-- The same in terms of the bit length of `G` alone. -/
theorem leafCount_short_le_sq {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G)
    (hX : IsShortDual G X ((12 * m) ^ 2)) : leafCount X ≤ (4 * leafCount G + 14) * leafCount G :=
  (leafCount_short_le hG hX).trans (by grw [rows_le_leafCount G])

variable {I : SamplingInstance}

theorem leafCount_instance : leafCount I = leafCount I.b + (leafCount I.S + (leafCount I.c + leafCount I.eighth)) := rfl

theorem leafCount_b_add_le : leafCount I.b + 3 ≤ leafCount I := by
  have parts := leafCount_instance (I := I)
  have : 0 < leafCount I.S ∧ 0 < leafCount I.c ∧ 0 < leafCount I.eighth :=
    ⟨BinaryTree.size_pos _, BinaryTree.size_pos _, BinaryTree.size_pos _⟩
  omega

variable {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {ε : Γ.ι → ℚ} (hm : PolyU Γ m)
  (hε : Poly Γ ε)
include hm hε

/-- Proposition 7.4: the number of samples is polynomial. -/
theorem pbd_events_shape : PBd Γ fun i => 1 + m i * blockLen (m i) (ε i) * 2 := by poly

/-- Proposition 7.5: the number of samples and rounds is polynomial. -/
theorem pbd_events_dual (hG : Poly Γ G) :
    PBd Γ fun i => 1 + Sampler.rounds (G i) * (2 + m i * blockLen (m i) (ε i / Sampler.rounds (G i)) * 2) := by poly

end QL.Sampler

namespace QL.Regev.Size

variable (s : Size) {β : ℕ}

theorem le_decBits : s.m ≤ s.decBits β := by
  rw [decBits]
  nlinarith

theorem bitlen_target_le {G X : Matrix (Fin s.m) (Fin s.m) ℤ} (bits : leafCount (G, X) ≤ β) (t : Words s.m s.log) :
    leafCount (G, X, s.target t) ≤ s.decBits β := by
  have indices := leafCount_le_mul (u := (Enumeration.list : List (Fin s.m))) fun i _ =>
    leafCount_nat_le_of_lt (i.2.trans Nat.lt_two_pow_self)
  have den i : (s.target t i).den ≤ 2 ^ s.log := Nat.le_of_dvd (by positivity) (by
    simpa [Size.target, Rat.divInt_eq_div] using Int.natCast_dvd.1 (Rat.den_dvd (t i).val (2 ^ s.log)))
  have abs i : |s.target t i| ≤ 2 ^ 0 := by
    rw [Size.target, abs_of_nonneg (by positivity), pow_zero, div_le_one (by positivity)]
    exact_mod_cast (t i).val_lt.le
  have ht := leafCount_fun_le (s.target t) fun i => leafCount_rat_le_of_le (den i) (abs i)
  rw [show (Enumeration.list : List (Fin s.m)).length = s.m from Enumeration.card_fin _] at indices
  rw [Enumeration.card_fin] at ht
  change leafCount G + leafCount X ≤ β at bits
  change leafCount G + (leafCount X + _) ≤ β + _
  nlinarith

theorem Polys.un_decBits {Γ : Ctx} {s : Γ.ι → Size} (h : Polys Γ s) {β : Γ.ι → ℕ} (hβ : PolyU Γ β) :
    PolyU Γ fun i => (s i).decBits (β i) :=
  hβ.un_add (((Poly.un_const _).un_mul h.m.un_succ).un_mul ((h.m.un_add h.log).un_add (.un_const 2)))

end QL.Regev.Size

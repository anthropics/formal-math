/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Conjectures
import QL.P01.Conjectures.Gap
import QL.P01.Conjectures.Genus
import QL.P01.Conjectures.Search
import QL.P01.Claims.Sharp
import QL.P01.SharpEnds.Close
import QL.Close.Words.Shapes
import QL.Machine.Runs.Halting
import QL.P01.Sharp.Remarks.Gaps
import QL.P01.Sharp.Remarks.Scale
import QL.Close.Format.Printed
import QL.Lattice.Geometry.Codes
import QL.Algo.Lattice.Given.Basic
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 1, Section 31.4: the conjectures and the notions in them are not void -/

public section

namespace QL.Iso

/-! ## Families and codes -/

section
open Codes Sharp Euclid Matrix Real RatLat Filter

/-- There is a family of Barnes-Wall lattices to which Conjecture 7.3 of [DvW22] applies. -/
theorem exists_isFamily_barnesWall : ∃ n Q, IsFamily ⊥ n Q ∧ ∀ i, IsScaledBarnesWall (Q i) := by
  choose G bw _ short using fun j => exists_barnesWall (j := j + 1) j.succ_pos
  have scaled (j) : IsScaledBarnesWall (ratM (G j)) :=
    ⟨_, _, 1, j.succ_pos, rfl, one_pos, (one_smul ..).symm, bw j⟩
  refine ⟨_, _, isFamily_rat ⊥ (fun _ _ lt => Nat.pow_lt_pow_right (by norm_num) (by omega))
    (fun j => (isBW (bw j)).1.map_intCast) (fun j i k => (short j i k).trans_lt ?_)
    ⟨1, .of_forall fun j => (formGap_barnesWall (scaled j)).2.trans ?_⟩, scaled⟩
  · have exponent_lt : 4 * (j + 1) < 63 * 4 ^ (j + 1) := by
      linarith [Nat.lt_pow_self (n := j + 1) (by norm_num : 1 < 4)]
    calc (16 : ℤ) ^ (j + 1) = 2 ^ (4 * (j + 1)) := by rw [pow_mul]; rfl
      _ < _ := pow_lt_pow_right₀ one_lt_two exponent_lt
  · rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (mod_cast Nat.one_le_pow _ _ four_pos) (by norm_num)

/-- Every code has a basis of its Construction A lattice. -/
theorem exists_isConstructionA {n p : ℕ} [NeZero p] (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    ∃ Q, IsConstructionA Q C.toAddSubgroup := by
  have rank : Module.finrank ℤ (preimage C.toAddSubgroup) = n :=
    (Submodule.equivMapOfInjective _ integerPoint_injective _).finrank_eq.trans (rk_consA _)
  let basis := Module.finBasisOfFinrankEq ℤ _ rank
  refine ⟨_, fun i => basis i, ?_, rfl⟩
  rw [Iso.rows, ← Function.comp_def, Set.range_comp]
  exact (Submodule.map_span (preimage C.toAddSubgroup).subtype _).symm.trans
    (by rw [basis.span_eq]; exact Submodule.map_subtype_top _)

end

/-! ## The genus -/

section
open Matrix

variable {r : ℕ} {S S' : Matrix (Fin r) (Fin r) ℚ}

/-- Isometric forms lie in one genus. -/
theorem Isometric.sameGenus (h : Isometric S S') : SameGenus S S' := by
  obtain ⟨U, unit, conj⟩ := h
  have over (R K : Type) [CommRing R] [Field K] [Algebra R K] [CharZero K] : EquivalentOver S S' R K := by
    refine ⟨U.map (↑), unit.map (Int.castRingHom R).mapMatrix, ?_⟩
    rw [← conj, ← Rat.coe_castHom, Matrix.map_mul, Matrix.map_mul, transpose_map]
    simp [Function.comp_def]
  exact ⟨over ℚ ℚ, fun p _ => over ℤ_[p] ℚ_[p]⟩

/-- The forms `x²` and `4x²` are equivalent over `ℚ`, but do not lie in one genus. -/
theorem not_sameGenus : EquivalentOver !![4] !![1] ℚ ℚ ∧ ¬SameGenus !![4] !![1] := by
  have posDef (a : ℚ) (ha : 0 < a) : PosDef !![a] := by
    convert PosDef.diagonal (d := ![a]) (by simpa)
    simp [diagonal_fin_one]
  refine ⟨⟨!![2], by simp [isUnit_iff_isUnit_det], by ext; norm_num [mul_apply]⟩, fun h => ?_⟩
  simpa using ((invariantsAreGenus _ _ _ (posDef 4 four_pos) (posDef 1 one_pos)).2 h).det

end

/-! ## The lower bounds -/

open Crypto Filter Real QL.Sharp

/-- No program tells a class from itself. -/
theorem IsFamily.distinguishHard_self {R n Q} (h : IsFamily R n Q) (f : ℕ → ℝ) :
    DistinguishHard n (fun i _ => Q i) f := by
  obtain ⟨a, short⟩ := h.short
  refine ⟨a, fun P fast => ?_⟩
  obtain ⟨i, ⟨solves, short⟩, pos⟩ := ((fast.and short).and (h.mono.tendsto_atTop.eventually_ge_atTop 1)).exists
  obtain ⟨input, given⟩ := Common.exists_gives (κ := n i ^ a) (x := ((fun _ => Q i : Fin 2 → _), Q i)) (by
    have pair := leafCount_fin_fun_le (f := fun _ : Fin 2 => Q i) (m := 1) (fun _ => le_rfl) le_rfl
    have whole :
        bitSize ((fun _ => Q i : Fin 2 → _), Q i) + 1 = 2 * (leafCount (fun _ : Fin 2 => Q i) + leafCount (Q i)) :=
      length_bitsOf _
    have := Nat.one_le_pow a _ pos
    unfold bitSize at *
    omega)
  have answer b := solves _ le_rfl (Q i) input b ⟨1, isUnit_one, by simp⟩ given
  obtain ⟨m₀, -, T₀, -, -, zero⟩ := answer 0
  obtain ⟨m₁, -, T₁, -, -, one⟩ := answer 1
  have wide {m} (y : BitVec (max m₀ m₁)) (le : m ≤ max m₀ m₁) {b : Bool} (short : Says (y.setWidth m) b) : Says y b :=
    short.trans (List.prefix_iff_getElem.2 ⟨by simpa using le, fun j hj => by simp at hj; simp [bitList]⟩)
  rw [outputWeight_setWidth (le_max_left m₀ m₁)] at zero
  rw [outputWeight_setWidth (le_max_right m₀ m₁)] at one
  replace zero := (zero.trans (outputWeight_mono_time (le_max_left T₀ T₁) _)).trans
    (outputWeight_mono fun y => wide y (le_max_left ..))
  replace one := (one.trans (outputWeight_mono_time (le_max_right T₀ T₁) _)).trans
    (outputWeight_mono (good' := (¬Says · (decide ((0 : Fin 2) = 0)))) fun y short other =>
      absurd (eq_of_marked_prefix (wide y (le_max_right ..) short) other) (by decide))
  linarith [(add_le_add zero one).trans (outputWeight_add_not_le _)]

end QL.Iso

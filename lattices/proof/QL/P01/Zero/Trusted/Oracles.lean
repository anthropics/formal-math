/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Messages
public import QL.Close.Vegas.Solves
public import QL.P01.Data.Poly.Relative
public import QL.P01.Data.RankTwoEnc
public import QL.Close.Letters.Exist
import QL.Close.Vegas.Exists
import QL.Tree.Bits

/-! # Sampling oracles with short answers exist; the messages to both oracles have injective codes -/

public section

namespace QL.ModuleLattices

open Alg Common

variable {cs : ℕ} {I : SamplingInstance}

/-- A pair is written with at least two bits. -/
theorem two_le_bitSize {α β : Type} [Enc α] [Enc β] {x : α × β} : 2 ≤ bitSize x :=
  (add_le_add (BinaryTree.size_pos _) (BinaryTree.size_pos _)).trans (leafCount_le_length_bitsOf x)

/-- An answer of at most `β'^(c_s)` bits is short. -/
theorem sampAns_of_bitSize_le {y : Fin I.D → ℤ} (le : bitSize y ≤ bitSize I ^ cs) : sampAns (2 * cs) I y := by
  refine (leafCount_le_length_bitsOf y).trans (le.trans ?_)
  have := (enc I).length_prefixCode
  rw [bitSize, bitsOf_eq, pow_mul]
  exact Nat.pow_le_pow_left (by unfold leafCount; nlinarith [sq_nonneg ((enc I).size - 1 : ℤ)]) _

/-- The zero vector is a short answer, as it is not longer than the center of the instance. -/
private theorem bitSize_zero_le (hcs : 1 ≤ cs) : bitSize (0 : Fin I.D → ℤ) ≤ bitSize I ^ cs := by
  have center : leafCount (0 : Fin I.D → ℤ) ≤ leafCount I.c := leafCount_fun_mono I.c fun j =>
    show 1 + 1 ≤ leafCount (I.c j).num + leafCount (I.c j).den from
      add_le_add (BinaryTree.size_pos _) (BinaryTree.size_pos _)
  have whole : leafCount I = leafCount I.b + (leafCount I.S + (leafCount I.c + leafCount I.eighth)) := rfl
  have zero : bitSize (0 : Fin I.D → ℤ) + 1 = 2 * leafCount (0 : Fin I.D → ℤ) := length_bitsOf _
  have posed : bitSize I + 1 = 2 * leafCount I := length_bitsOf _
  exact le_trans (by omega) (Nat.le_self_pow (by omega) _)

/-- Proof of Corollary 24.8: there is a law for a Gaussian sampling oracle if `c_s ≥ 5`. -/
theorem nonempty_gaussOn (hcs : 5 ≤ cs) (I : SamplingInstance) :
    (gaussOn (fun I y => bitSize y ≤ bitSize I ^ cs) I).Nonempty := by
  by_cases valid : I.Valid
  swap
  · exact ⟨.pure 0, fun h => (valid h).elim, fun y possible =>
      (PMF.mem_support_pure_iff ..).1 possible ▸ bitSize_zero_le (by omega)⟩
  obtain ⟨μ, close, short⟩ := nonempty_gaussBits_of_valid valid
  refine ⟨μ, close, fun y possible => ?_⟩
  have answer : leafCount y ≤ leafCount I ^ 4 := short y possible
  have written : leafCount I ≤ bitSize I := leafCount_le_length_bitsOf _
  have two : 1 + 1 ≤ leafCount I := add_le_add (BinaryTree.size_pos _) (BinaryTree.size_pos _)
  calc _ ≤ 2 * leafCount y := (Nat.le_succ _).trans_eq (length_bitsOf y)
    _ ≤ bitSize I * bitSize I ^ 4 := Nat.mul_le_mul (by omega) (answer.trans (Nat.pow_le_pow_left written 4))
    _ ≤ _ := (pow_succ' ..).ge.trans (Nat.pow_le_pow_right (by omega) hcs)

theorem gaussianExists : GaussianExists := by
  refine ⟨fun cs hcs => ⟨fun I => ⟨_, .pure 0, fun y possible _ _ =>
    (PMF.mem_support_pure_iff ..).1 possible ▸ bitSize_zero_le hcs, rfl⟩⟩, fun cs hcs => ?_⟩
  let L : OracleClass sampSig.Query sampSig.Answer :=
    fun I => PMF.map some '' gaussOn (fun I y => bitSize y ≤ bitSize I ^ cs) I
  have total : L.Total := ⟨fun I => (nonempty_gaussOn hcs I).image _⟩
  have le I : L I ⊆ gaussians cs I :=
    Set.image_mono fun _ mem => ⟨mem.1, fun y possible _ _ => mem.2 y possible⟩
  obtain ⟨K, speaks, kept⟩ := Letter.exists_speaks L
  refine ⟨K, speaks.mono le, fun t possible => (kept _ ?_ t possible).mono le⟩
  rintro I _ ⟨μ, mem, rfl⟩ y possible
  obtain ⟨_, drawn, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 possible
  exact mem.2 y drawn

end QL.ModuleLattices

namespace QL.Part3

open _root_.QL.RankTwo

variable {k : ℕ}

instance : Enc.Injective (bothSig k).Query := inferInstanceAs (Enc.Injective (SamplingInstance ⊕ Query (EN k)))

instance : ∀ x, Enc.Injective ((bothSig k).Answer x)
  | .inl I => inferInstanceAs (Enc.Injective (Fin I.D → ℤ))
  | .inr _ => inferInstanceAs (Enc.Injective (Matrix (Fin 2) (Fin 2) (EN k) ⊕ (standard (EN k)).Sub))

end QL.Part3

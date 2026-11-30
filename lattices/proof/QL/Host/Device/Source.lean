/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Carries
public import QL.Host.Device.Prologue
public import QL.Run.Short.Basic

/-! # What determines a program; one code for a family of texts -/

public section

namespace QL.Machine

open QL.BinaryTree Alg Crypto Crypto.Lang

/-- What determines a program: the code for the tree machine, the exponents of the number of rounds, the level. -/
structure Source : Type where
  code : BinaryTree
  a : ℕ × ℕ
  level : Par

variable {ι : Type} {L E : ι → ℕ} {input : ι → List Word}

/-- One code follows the texts `t i`, for a number of rounds that is polynomial in the level. -/
theorem _root_.QL.Feas.exists_follows {S : ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (List Bool)}
    (h : Feas (top L input) ans t) (hE : PBd (top L input) E) : ∃ᵈ (c : BinaryTree) (a : ℕ × ℕ), ∀ i,
      Follows (ans i) c (input i) (L i) (E i) (roundsAt a (L i)) (t i) ∧
        (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ roundsAt a (L i) := by
  obtain ⟨c, K, hK, h⟩ := h.exists_bound
  obtain ⟨a, ha⟩ := ((PBd.const 2).mul (((PBd.const 6).add hK).add ((hK.add (.const 1)).mul hE))).exists_lt
  have rounds i : 2 * (6 + K i + (K i + 1) * E i) ≤ roundsAt a (L i) :=
    (ha i).le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
  exact ⟨c, a, fun i => ⟨⟨K i, (h i).1, rounds i⟩, fun q o => ((h i).2.2 q o).trans (by have := rounds i; omega)⟩⟩

end QL.Machine

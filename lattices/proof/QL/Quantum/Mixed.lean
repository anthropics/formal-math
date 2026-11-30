/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Density.Families
import QL.Quantum.Ops.Finite
import QL.Comb.List.Basic
public import QL.Quantum.Uniform.Op

/-! # Uniform circuits on numbered wires -/

public section

namespace QL

open Crypto Matrix Ket QL.BinaryTree

/-- A function of the data and of a bit string is the answer of a program that is computed from the data, for any
number of steps from `f i` on. -/
theorem Poly.exists_answer_with {Γ : Ctx} (hΓ : (QCtx.of Γ).Ok) (inp : Poly Γ Γ.inp) {P : Γ.ι → List Bool → Prop}
    (small : Small Γ (fun _ => List Bool) P) {y : (Γ.ext (fun _ => List Bool) P).ι → List Bool} (h : Poly _ y) :
    ∃ (c : Γ.ι → BinaryTree) (f : Γ.ι → ℕ), Poly Γ c ∧ PolyU Γ f ∧
      ∀ i x hx, ∀ f' ≥ f i, answer (c i) f' x = y ⟨i, x, hx⟩ := by
  obtain ⟨c, t, ht, h⟩ := h.1
  obtain ⟨f, hf, le⟩ := (hΓ.ext small).exists_le (ht.add (.const 6))
  exact ⟨_, f, PolyT.beside inp c, hf, fun i x hx f' more =>
    (h ⟨i, x, hx⟩).answer_beside ((le ⟨i, x, hx⟩).trans more)⟩

end QL

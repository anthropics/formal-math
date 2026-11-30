/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Elim
public import QLStatement.Base.Registers.Qubits
import QL.Data.Matrix.Basic

/-! # Polynomial time: linear algebra over `𝔽₂` -/

public section

namespace QL.Poly

open Matrix F2

variable {Γ : Ctx} {D : Γ.ι → ℕ} {o : ∀ i, List (V (D i))} {z : ∀ i, V (D i)}

theorem leafCount_vec {D : ℕ} (u v : V D) : QL.leafCount u ≤ QL.leafCount v * (2 + 1) := by
  refine leafCount_fun_le_mul fun j => ?_
  have := leafCount_zmod_le (u j)
  have := leafCount_lt_leafCount_zmod (v j)
  omega

theorem small_vec (hz : Poly Γ z) : Small Γ (fun i => V (D i)) fun _ _ => True :=
  .of_le (hz.leafCount.mul (.const _)) fun _ _ _ => leafCount_vec ..

@[poly] theorem orthList (hD : PolyU Γ D) (ho : Poly Γ o) : Poly Γ fun i => Echelon.orthList (D i) (o i) :=
  orthList_field (const 1) (.zmod (q := fun _ => 2) (const 2)) hD ho

@[poly] theorem mem_span_f2 (ho : Poly Γ o) (hz : Poly Γ z) :
    Poly Γ fun i => z i ∈ Submodule.span (ZMod 2) {u | u ∈ o i} := by
  simp only [Echelon.mem_span_iff_orthList]
  exact list_forall (by poly) (by poly)

end QL.Poly

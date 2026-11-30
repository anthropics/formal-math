/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Groups.ClassState
public import QLStatement.P01.Lemmas.Groups.SignGroup
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! TRUSTED; no machine here. Paper 1, Section 1.2: the class state for a function `f` of the Gram matrix, in the
Hilbert space with the basis states `|a, M⟩`. -/

public section

namespace QL.Part1.Outline

open Matrix Pair
open Sieve (Classes)

variable {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (κ : ℕ) (f : Matrix (Fin r) (Fin r) ℚ → ℂ)

/-- The bases of `J^♯`. -/
abbrev Bases : Type := {B : Fin r → dualLat G // IsBasis (vecs B) (dualLat G) ℚ}

/-- The Hilbert space with the basis states `|a, M⟩`. -/
abbrev Space : Type := lp (fun _ : (Fin r → Classes G κ) × Matrix (Fin r) (Fin r) ℚ => ℂ) 2

/-- `(B mod 2^κ J, Gram(B))`; the coordinates of `y ∈ J^♯` in the dual basis are the integers `G y`. -/
@[expose] def entries (B : Bases G) : (Fin r → Classes G κ) × Matrix (Fin r) (Fin r) ℚ :=
  (fun i => Submodule.Quotient.mk fun j => ((ratM G *ᵥ (B.1 i).1) j).num, gramOn (ratM G).bilin (vecs B.1))

open Classical in
/-- `f(Gram(B)) |B mod 2^κ J, Gram(B)⟩`; the class state `Θ` is the sum of these vectors. -/
@[expose] noncomputable def term (B : Bases G) : Space G κ :=
  f (gramOn (ratM G).bilin (vecs B.1)) • lp.single 2 (entries G κ B) 1

variable {G κ} (γ : Classes G κ ≃ₗ[ℤ] Classes G κ)

/-- The operator `|a, M⟩ ↦ |γ a, M⟩` maps `Θ` to `Ψ`. -/
@[expose] def MapsTo (Θ Ψ : Space G κ) : Prop := ∀ a M, Ψ (γ ∘ a, M) = Θ (a, M)

end QL.Part1.Outline

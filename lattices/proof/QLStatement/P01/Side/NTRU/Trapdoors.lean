/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import QLStatement.Base.Tasks.Linear
public import QLStatement.P01.Data.Modules

/-! TRUSTED. Paper 1, the text after Corollaries 13.6 and 13.8: the gap of [FPS22, Section 2.4], the line of the
trapdoors and the search NTRU module problem of [PS21, Definition 3.6]. Nothing is assumed. -/

public section

/-- The gap `γ(M) = nd M / min nd L'`, where `L'` ranges over the lines of `M`; text after Corollary 13.6. -/
@[expose] noncomputable def QL.Euclid.gap {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) (ζ : F ≃ₗᵢ[ℝ] F) (M : Submodule ℤ F) : ℝ :=
  normalizedDet M / sInf (normalizedDet '' {L | IsLine n ζ L M})

/-- `(f, g)` is a trapdoor of the `(γ, q)`-NTRU instance `h`; text after Corollary 13.8. -/
structure QL.NTRU.IsTrapdoor {n q : ℕ} [NeZero n] (γ : ℝ) (h : NegacyclicMod n q) (f g : Negacyclic ℤ n) : Prop where
  mem : pair f g ∈ ntru h
  ne_zero : pair f g ≠ 0
  left : √n * ‖embed f‖ ≤ √q / γ
  right : √n * ‖embed g‖ ≤ √q / γ

namespace QL.NTRU

open Negacyclic

/-- A `(γ, q)`-NTRU instance `h` with `γ > √2`, the line `L` of `M_h` that contains the trapdoors, a pair being written
as the row of its `2n` coefficients, and the element `x = g/f` of `K`. -/
structure ModuleInstance : Type where
  a : ℕ
  q : ℕ
  h : NegacyclicMod (2 ^ a) q
  L : Submodule ℤ (Fin (2 ^ a + 2 ^ a) → ℤ)
  x : Negacyclic ℚ (2 ^ a)
  two_le : 2 ≤ q
  trapdoor : ∃ γ f g X, √2 < γ ∧ IsTrapdoor γ h f g ∧ x * map (Int.castRingHom ℚ) f = map (Int.castRingHom ℚ) g ∧
    Euclid.IsLine (2 ^ a) (zetaVec _ (2 ^ a)) X (lat h) ∧ vec f g ∈ X ∧
    ∀ u v : Negacyclic ℤ (2 ^ a), Fin.append u.coefficients v.coefficients ∈ L ↔ vec u v ∈ X

/-- Text after Corollary 13.8: in polynomial time `V` computes `x` from `L`, and `W` computes `L` from `x`. -/
@[expose] def LineAndElement (V W : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  FPBy V C (fun i : ModuleInstance => (i.h, i.L)) (·.x) ∧ FPBy W C (fun i : ModuleInstance => (i.h, i.x)) (·.L)

end QL.NTRU

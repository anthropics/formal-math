/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartOne
import QL.Algo.Lattice.Given.Basic
import QL.Algo.Lattice.Data.Words
import QL.Algo.Lattice.Given.Sizes
import QL.Data.ZModule.Vectors
public import QL.P01.Sampler.Dual
public import QL.P01.Sieve.Group.Signs
public import QL.Quantum.Built.Prepare.Regev.Window

/-! # The discrete Gaussians of the trusted statements of Part 1 are those of the proofs -/

public section

namespace QL

open Matrix Sieve Sampler MLWE
open Pair (ofDual)

namespace IntLat

variable {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {Sg : Matrix (Fin m) (Fin m) ℚ} {ε : ℚ}

/-- `gaussProb` is the law of the integers that represent a sample. -/
theorem gaussProb_eq (hG : Matrix.PosDef G) (hS : (ratM G * Sg).PosDef) (c : Fin m → ℚ) (S : Set (Fin m → ℤ)) :
    gaussProb G Sg c S = ((sharpLaw (realM G) (Sg.map (↑)) fun i => c i).map ints).prob S := by
  have form_sharp_sub (n : Fin m → ℤ) :
      (ratM G).bilin (ofDual G n - c) (Sg⁻¹ *ᵥ (ofDual G n - c)) = quad (ratM G * Sg)⁻¹ (ratV n - ratM G *ᵥ c) := by
    rw [← quad_inv_mul hG.map_intCast, mulVec_sub, ofDual, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]
  have pos : ((ratM G * Sg).map (↑) : Matrix _ _ ℝ).PosDef := Matrix.posDef_map_ratCast_iff.2 hS
  have exponent (n : Fin m → ℤ) : (((ratM G).bilin (ofDual G n - c) (Sg⁻¹ *ᵥ (ofDual G n - c)) : ℚ) : ℝ) =
      quad ((ratM G * Sg).map (↑) : Matrix _ _ ℝ)⁻¹ fun i => n i - (realM G *ᵥ fun i => (c i : ℝ)) i := by
    rw [form_sharp_sub, ← Rat.coe_castHom, Matrix.inv_map_ringHom, ← quad_map]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct])
  rw [map_ints_sharpLaw (posDef_realM hG) (cast_mul ▸ pos), ← cast_mul, dualLaw, formLaw,
    pr_gaussianLaw (gaussSummable_form pos.inv _)]
  simp only [gaussProb, exponent, gaussianShare]

/-- PAPER. Definition 1.3: an element `y` of `Λ♯` is represented by the integers `b(y, e_i)`, and `gaussProb`, in
Theorem 1.4 (c) and Corollary 1.5 (b), is the distribution of these integers under `D_{Λ♯,√Σ,c}`. -/
theorem gaussProb_eq_sharpLaw {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {Sg : Matrix (Fin m) (Fin m) ℚ}
    (hG : Matrix.PosDef G)
    (hS : (ratM G * Sg).PosDef) (c : Fin m → ℚ) (S : Set (Fin m → ℤ)) :
    let b : Matrix (Fin m) (Fin m) ℝ := G.map (↑)
    (∀ n : Fin m → ℤ, ∃! y : Sampler.sharp b, ∀ i, b.bilin y (Pi.single i 1) = n i) ∧ gaussProb G Sg c S =
      (sharpLaw b (matR Sg) fun i => c i).prob {y | ∃ n ∈ S, ∀ i, b.bilin y (Pi.single i 1) = n i} := by
  intro b
  have pos : b.PosDef := posDef_realM hG
  have entry (y i) : b.bilin y (Pi.single i 1) = (b *ᵥ y) i := by
    rw [pos.isSymm.bilin_comm, bilin_apply, single_one_dotProduct]
  have spells (y : Sampler.sharp b) (n : Fin m → ℤ) : (∀ i, b.bilin y (Pi.single i 1) = n i) ↔ ints y = n := by
    simp only [entry, ← cast_ints, Int.cast_inj, funext_iff]
  simp only [spells, exists_eq_right']
  exact ⟨(ints_bijective pos).existsUnique, (gaussProb_eq hG hS c S).trans (PMF.pr_map ..)⟩

end IntLat

end QL

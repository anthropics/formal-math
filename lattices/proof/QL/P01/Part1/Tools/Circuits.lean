/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Rat.Frame
public import QL.P01.Part1.States
import QL.Lattice.Gauss.Mass.Basic
import QL.Data.Sizes.Rules
import QL.LinAlg.Form.Rational
public import PaperDefs.Common.Lattices

/-! # Gaussian states for a lattice in a Euclidean space (Lemma A.11) -/

public section

namespace QL.Part1

open Crypto Matrix Ket Real

open Euclid Module InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F} {m : ℕ}
  {e : Basis (Fin m) ℤ L} {G : Matrix (Fin m) (Fin m) ℚ} {aSq sSq : ℚ} {a s : ℝ}

/-- The condition `s ≥ a ‖ẽ_i‖`, read on the Gram matrix. -/
private theorem mul_gsSq_le (hL : IsDiscreteLattice L) (hG : G.map (Rat.cast : ℚ → ℝ) = gram ℝ fun i => (e i : F))
    (ha : 0 < a) (ea : a ^ 2 = aSq) (es : s ^ 2 = sSq) {i : Fin m}
    (wide : a * ‖gramSchmidt ℝ (fun i => (e i : F)) i‖ ≤ s) :
    aSq * gsSq G i ≤ sSq := by
  have length : ((gsSq G i : ℚ) : ℝ) = ‖gramSchmidt ℝ (fun i => (e i : F)) i‖ ^ 2 :=
    IsGram.gsSq_eq ⟨hG.symm, (hL.isBasis e).indep⟩ i
  refine Rat.cast_le (K := ℝ).1 ?_
  calc ((aSq * gsSq G i : ℚ) : ℝ) = (a * ‖gramSchmidt ℝ (fun i => (e i : F)) i‖) ^ 2 := by
        rw [Rat.cast_mul, length, ← ea, mul_pow]
    _ ≤ s ^ 2 := by gcongr
    _ = sSq := es

/-- In the coordinates of the basis, `D_{L,s}` is the Gaussian of the Gram matrix. -/
private theorem real_latticeGaussian (hL : IsDiscreteLattice L) (hs : 0 < s) (z : Fin m → ℤ) :
    (latticeGaussian L s 0).real (∑ i, z i • e i) = (formLaw ((s ^ 2)⁻¹ • gram ℝ fun i => (e i : F)) 0).real z := by
  have basis := hL.isBasis e
  have law := basis.coordLaw_eq_formLaw s 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at law
  rw [← law, ← basis.map_coordLaw hs, ← PMF.real_map_of_injective _ basis.point.injective]
  exact congrArg _ (Subtype.ext (by simp [basis.coe_point, latticePoint_apply]))

open Common Regev in
/-- PAPER. Lemma A.11, the printed form: a lattice in a Euclidean space. A program as in `SuperpositionCircuit` (the
form in coordinates, proved in `QL/Named/PartOneStates`) writes, from `m`, `β`, `ε`, `a²`, a unitary circuit that takes
the Gram matrix and `s²` as input; for a basis `(e_i)` of `L` it maps `|0⟩` to within `5 m exp(-π a²) + ε` of
`∑_z D_{L,s}(∑ z_i e_i)^(1/2) |z⟩ ⊗ |0⟩`. -/
theorem superposition_lattice [Means] {𝒢 : GateSet} {P : Prog Empty Empty} {C : ℕ}
    (circuit : SuperpositionCircuit 𝒢 P C) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {L : Submodule ℤ F} {m : ℕ} (e : Basis (Fin m) ℤ L) {G : Matrix (Fin m) (Fin m) ℚ}
    {ε aSq sSq : ℚ} {a s : ℝ} {β : ℕ} (hL : IsDiscreteLattice L) (pos : 1 ≤ m)
    (hG : ∀ i j, (G i j : ℝ) = ⟪(e i : F), e j⟫_ℝ) (ε_pos : 0 < ε) (ε_le : ε ≤ 1 / 2) (ha : 0 < a) (hs : 0 < s)
    (ea : a ^ 2 = aSq) (es : s ^ 2 = sSq) (large : exp (-π * a ^ 2) ≤ 1 / (24 * m))
    (wide : ∀ i, a * ‖gramSchmidt ℝ (fun i => (e i : F)) i‖ ≤ s) (bits : leafCount (G, aSq, sSq, ε) ≤ β) :
    let K := kleinBits β
    let U (x : KleinInput m β aSq ε) :=
      (Staged.map fun _ : Unit => 0).seq (superposition aSq ε K (kleinReg m aSq ε K) x.G x.sSq)
    Builds 𝒢 P (UnaryNumber.mk m, UnaryNumber.mk β, ε, aSq) ((β + ⌈aSq⌉₊ + 2) ^ C) U ∧
    ∃ x : KleinInput m β aSq ε, x.G = G ∧ x.sSq = sSq ∧ StateNear (Prod.map Words.val id) ((U x).mat · ())
      (besideZero fun z => √((latticeGaussian L s 0).real (∑ i, z i • e i))) (5 * m * exp (-π * a ^ 2) + ε) := by
  have gram_eq : G.map (Rat.cast : ℚ → ℝ) = gram ℝ fun i => (e i : F) := Matrix.ext hG
  let x : KleinInput m β aSq ε :=
    { G, sSq, bits
      posDef := Matrix.posDef_map_ratCast_iff.1 (gram_eq ▸ (hL.isBasis e).posDef_gram)
      wide i := mul_gsSq_le hL gram_eq ha ea es (wide i) }
  have aSq_pos : 0 < aSq := Rat.cast_pos.1 ((pow_pos ha 2).trans_eq ea)
  obtain ⟨built, near⟩ := circuit m β aSq ε pos ε_pos ε_le aSq_pos (ea ▸ large)
  refine ⟨built, x, rfl, rfl, ?_⟩
  simp only [real_latticeGaussian hL hs, ← gram_eq, ea, es]
  exact x.law_eq ▸ near x

end QL.Part1

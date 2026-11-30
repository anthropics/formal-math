/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Programs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import PaperDetails.Common.Circuit

/-! # Paper 2: Problem 23.2, short vectors from a decoding algorithm for the dual lattice; classical tests -/

@[expose] public section

namespace QL.P02

open Common Matrix

section
variable {d r : ℕ}

/-- The point with the coefficients `x` in the dual basis `(b_j^*)`. -/
noncomputable def dualPoint (B : RatMatrix d r) (x : Fin r → ℚ) : EuclideanSpace ℝ (Fin d) :=
  toSpace ((B * (Bᵀ * B)⁻¹) *ᵥ x)

/-- Problem 23.2, the instances: `X = B ℤ^r`, `R = 2^l ≥ 6 √r max ‖b_j^*‖ / s`, and for `e ∼ D_(R⁻¹ X^*, s)` the
algorithm `𝒪` returns `e` on the input `e + X^*` with probability at least `0.997`. Points are given by their
coefficients in the basis `R⁻¹ (b_j^*)`, cosets by these modulo `R`. -/
def DecodesDual (B : RatMatrix d r) (s : ℚ) (l : ℕ) (𝒪 : RandomFunction (Fin r → ZMod (2 ^ l)) fun _ => Fin r → ℤ) :
    Prop :=
  HasIndependentColumns B ∧ 0 < s ∧ (∀ j, 6 * √r * ‖dualPoint B (Pi.single j 1)‖ / s ≤ 2 ^ l) ∧ 0.997 ≤
    (∑' e : Fin r → ℤ, gaussianWeight s (dualPoint B fun j => e j / 2 ^ l) * (𝒪 (fun j => e j) (some e)).toReal) /
      ∑' e : Fin r → ℤ, gaussianWeight s (dualPoint B fun j => e j / 2 ^ l)

/-- Problem 23.2, the solutions: `r` independent lattice vectors of norm at most `g / s`. -/
def AreShort (B : RatMatrix d r) (s : ℚ) (g : ℝ) (v : Fin r → RatVector d) : Prop :=
  AreIndependentLatticeVectors B v ∧ ∀ i, ‖toSpace (v i)‖ ≤ g / s

end

/-- Definition 20.1: the test `T`, which reads `p` binary digits of each sample, is a `δ`-distinguisher for
`LWE_(k,m,q,α)`. -/
def DistinguishesLWE (k m q p : ℕ) [NeZero q] (α δ : ℚ) (T : Samples (ZMod q) (ZMod (2 ^ p)) m k → PMF Bool) : Prop :=
  δ ≤ Cryptography.testAdvantage T (lweTorus k m q p α) (uniformLaw _)

/-- A Boolean circuit as a randomized algorithm: the input is written at the beginning of the input wires, the last
`coins` of them get fair bits, and `read` reads the output wires; no answer if the input is too long. -/
noncomputable def circuitWithCoins {I O : Type} [Enc I] (coins : ℕ) (D : BoolCircuit) (read : List Bool → Option O) :
    RandomFunction I fun _ => O := fun x => (PMF.uniformOfFintype (Fin coins → Bool)).map fun u =>
  if (bitsOf x).length + coins ≤ D.inputs then
    read (D.eval (.ofFn (fun i : Fin (D.inputs - coins) => (bitsOf x).getD i false) ++ .ofFn u)) else none

/-- The classical program, with coins and without an oracle, returns a `good` output with probability at least `p`, in
time polynomial in `u` and the length of `x`; the oracle in `Runs` has no query. -/
def FindsAlone {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (u : ℕ) (x : α) (good : γ → Prop) (p : ℝ) : Prop :=
  P.Runs (I := Empty) (O := fun _ => Unit) u x nofun nofun 0 fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}

end QL.P02

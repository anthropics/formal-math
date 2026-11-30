/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.P01.Lemmas.Groups.ClassState
public import QLStatement.P01.Text.One.Inputs

/-! TRUSTED. Paper 1, Section 3: the class state of Definition 3.4 on the strings of its register, and the circuit of
Proposition 3.8 that prepares it. -/

public section

namespace QL.Sieve

open Matrix Pair

variable {r ν : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (κ : ℕ)

/-- The string `|B mod 2^κ J, Gram(B), T⟩`; the coordinates of `y ∈ J^♯` in the dual basis are the integers `G y`. -/
@[expose] noncomputable def classString (p : (Fin r → dualLat G) × Matrix (Fin r) (Fin ν) ℤ) : Option (Str r ν) :=
  some (fun i => classRep G κ fun j => ((ratM G *ᵥ (p.1 i).1) j).num, gramOn (ratM G).bilin (vecs p.1), [], p.2)

open Classical in
/-- Definition 3.4: the class state `Θ = Z^(-1/2) ∑ f(B, T) |B mod 2^κ J, Gram(B), T⟩`. -/
@[expose] noncomputable def classVector (s sStar : ℝ) (ν : ℕ) : Option (Str r ν) → ℂ :=
  ((√(classNorm (dualLat G) (ratM G) s sStar r ν) : ℝ) : ℂ)⁻¹ •
    ∑ᶠ p ∈ Pair.pairs (dualLat G) r ν, (amp (ratM G) s sStar p : ℂ) • Pi.single (classString G κ p) 1

noncomputable instance {β d : ℕ} {ε : ℚ} : Enc (ClassReg r β d ε) := inferInstance

end QL.Sieve

namespace QL.IntLat

open Crypto Real Sieve

/-- Proposition 3.8, under (3.2), `2 d R ≤ 2^κ`, with `ν = 4 r d`, `s² = d R` and `s_*² = s² (r + 2d) / 3`. The number
`β` bounds the bits of `(R, ε)` and those of `G` and `(χ_i)`; as the bits of `ε` count, `log (1 / ε)` adds nothing to
the bound. -/
@[expose] def PrepCircuit [Means] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (r β : ℕ) (R : ℚ) (d κ : ℕ) (ε : ℚ), 1 ≤ r → 2 ≤ R → 0 < ε → ε ≤ 1 / 2 → leafCount (R, ε) ≤ β →
    9 + 4 * log r ≤ d → 2 * d * R ≤ 2 ^ κ →
    Common.Builds 𝒢 P (UnaryNumber.mk r, UnaryNumber.mk β, R, UnaryNumber.mk d, UnaryNumber.mk κ, ε)
      ((β + d + κ + 2) ^ C)
      (fun x : UnitsData r β R => prepCircuit β R d κ ε x.G x.W) ∧
    ∀ x : UnitsData r β R, StateNear id ((prepCircuit β R d κ ε x.G x.W).mat · ())
      (besideZero (classVector x.G κ √(d * R) √(d * R * (r + 2 * d) / 3) (4 * r * d)))
      (√(3 * (4 * r * d + r + r * (4 * r * d)) * exp (-d)) + ε)

end QL.IntLat

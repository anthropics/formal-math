/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Problem

/-! TRUSTED. Paper 2, after Problem 23.2: the classical version of Theorem C, with oracles and with circuits. -/

public section

namespace QL.P02.End

open Common Real

variable [Rounding]

/-- The conclusion of Theorem C with `c` in the definition of `ε` and `c'` in the approximation factor. -/
@[expose] def SpansWithin {n : ℕ} (I : Lwe) (c c' : ℕ) (B : RatMatrix n n) (v : Fin n → QVec n) : Prop :=
  AreIndependentLatticeVectors B v ∧ Covers B (c' * n / I.α) (I.eps c n) v ∧
    (SmoothingFiltration n (I.eps c n) (c' * n / I.α)).IsSolution B v ∧
    (MinimaFiltration n (c' * n * √(logb 2 (n * I.m * log (2 / I.α) / I.δ)) / I.α)).IsSolution B v

/-- P02 Section 23.1. THE CLASSICAL VERSION OF THEOREM C for `q ≥ 2^(n/2)` and distinguishers that are stateless
oracles. Assumed: `R` solves Problem 23.2, with `g √r` for its number, with an oracle. The factor is `g` times that of
Theorem C, whose constant is `c`. -/
@[expose] def ClassicalC (R P : PolyOracleProgram) (g c : ℕ) : Prop := SolvesShort R g → P.Untold ∧
  ∃ (_ : Picks) (_ : Minimal) (solver : ShortSolver), Picks.Allowed c ∧ solver.Plays R ∧
  ∀ (n) (I : Lwe) (B : RatMatrix n n), I.Numbers n → √2 ^ n ≤ I.q → HasIndependentColumns B →
    let u := I.ratio + I.k + I.p
    P.Executes u (I.numbers, B) (fun _ => 8) ((I.forTest n (failure 9 4 n)).solving solver.handing g (scalesOn B)) ∧
      ∀ T, I.Distinguishes T → P.Runs u (I.numbers, B) T.spec ⊤ ⊤ (Likely (1 - 2⁻¹ ^ n) (SpansWithin I c (c * g) B))

/-- P02 Section 23.1. THE SAME for distinguishers that are classical randomized circuits. Assumed: `R` solves Problem
23.2 for `g √r` if it is given a circuit. A run of the test is a run of the circuit `C`. -/
@[expose] def ClassicalCircuits (R P : PolyOracleProgram) (g c : ℕ) : Prop := SolvesShortFrom R g → P.Untold ∧
  ∃ (_ : Picks) (_ : Minimal) (solver : CircuitSolver) (write : Writer),
    Picks.Allowed c ∧ solver.Plays R ∧ write.Decodes ∧
  ∀ (n) (I : Lwe) (B : RatMatrix n n) (C : Coined), I.Numbers n → √2 ^ n ≤ I.q → HasIndependentColumns B →
    let u := I.ratio + I.k + I.p
    P.Executes (I := Empty) (O := fun _ => Unit) u (I.numbers, B, C) (fun _ => 0)
        (((I.forTest n (failure 9 4 n)).solving (solver.handing write C) g (scalesOn B)).via (fun _ => 8) C.test).inl ∧
      (I.Distinguishes (C.orc List.head?) →
        P.Returns u (I.numbers, B, C) (Likely (1 - 2⁻¹ ^ n) (SpansWithin I c (c * g) B)))

end QL.P02.End

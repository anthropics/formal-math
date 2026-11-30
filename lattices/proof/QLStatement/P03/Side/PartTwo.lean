/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Solvers
public import QLStatement.P03.Text.Two.Better

/-! TRUSTED. Paper 3, Part 2: claims on programs in the running text (Section 14; end of the proof of Proposition
20.4). -/

public section

namespace QL.P03

open QL.Common Real Matrix

/-- P03 Section 14: «for `m` and `1/δ` at most polynomial in `n`». -/
structure LweArgs.PolyBounded (a : LweArgs) (c : ℝ) (n : ℕ) : Prop where
  samples : a.m ≤ (n : ℝ) ^ c
  success : 1 / a.δ ≤ (n : ℝ) ^ c

/-- `ℓ_α` and `lg (α q) = ℓ_q - ℓ_α` are large compared with `lg n`. -/
structure LweArgs.LargeLogs (a : LweArgs) (η : ℝ) (n : ℕ) : Prop where
  noise : 48 / η * logb 2 n ≤ lgInv a.α
  modulus : 6 * logb 2 n ≤ logb 2 (a.α * a.q)

/-- P03 Section 14; nothing is assumed; range of Corollary 19.4. A solution of `SIVP_γ` for `Λ^⊥(A)`, for the factor `γ`
of the corollary, that is conditionally independent of the errors given `A` (as in `Inverts`) suffices to find the
secret with probability at least `1/2`. -/
@[expose] def InvertsAtRank (C₁ C₂ C₃ C : ℝ) (P : PolyOracleProgram) : Prop :=
  ∃ f : ∀ {N k q p : ℕ}, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Fin k → ZMod q,
    AtRank C₁ C₂ C₃ C fun N k q p α γ => ∀ [NeZero q],
      (∀ x : Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N), P.Maps 0 x (f x)) ∧
      ∀ (s : Fin k → ZMod q) (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N)),
        (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
        1 / 2 ≤ ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map fun z => f (x, z)).prob {o | o = s}

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-- From `x`, `b` and `V` the program `M` computes, in time quasi-linear in `(N b)^d (1 + V.size)`, a unitary
implementation `U` of the algorithm `A` for the bases of size at most `b`, with at most `N^c` copies of `V` or of its
inverse and at most `(N b)^d (1 + |V|)` gates. The registers of `V` are cut to the instances of size `N^c`. The other
steps of `U` serve for every circuit with these registers. -/
@[expose] def Rewrites {α : Type} [Enc α] (M : Crypto.Prog Empty Empty) (c d N b : ℕ) (x : α)
    (V : QuantumCircuit G) {r : ℕ} (A : SivpAlg r) (f : ℝ) : Prop :=
  let T : ℕ := (N * b) ^ d * (V.size + 1) * (V.size.log2 + 2) ^ d
  let V' := shorten N (N ^ c) V
  DeterministicTime M (x, unary b, V) T fun U : QuantumCircuit G => U.WellFormed ∧ U.Unitary ∧
    U.gates.length ≤ (N * b) ^ d * (1 + V.gates.length) ∧
    (∃ S Z, S.calls ≤ N ^ c ∧ Copied S V' U Z ∧ S.Implements V' U.law ∧
      ∀ W : QuantumCircuit G, W.WellFormed → W.inputQubits = V'.inputQubits → W.outputQubits = V'.outputQubits →
        S.Builds W (A.box b) U.inputQubits U.outputQubits) ∧
    ∀ B, HasIndependentColumns B → bitSize B ≤ b →
      1 - 2⁻¹ ^ r ≤ (SIVP r (2 ^ f)).wins B (U.solver (O := fun _ => Fin r → RatVector r) B)

variable (G) [Invert.Methods] [T : Common]

/-- P03, proof of Proposition 20.4; nothing is assumed; range of Lemma 20.3. The algorithm of the lemma in each rank
`r ≤ N'`; the bound `b` for the length of the input holds for the given rational numbers too. -/
@[expose] def RoundImplemented [Circuits] (i : ℕ) (ξ : ℝ) (M : Crypto.Prog Empty Empty) (d : ℕ) : Prop := let c := T.c i
  ∀ (N : ℕ) (f x : ℝ) (f₀ x₀ : ℚ) (V : QuantumCircuit G), RoundRange c N f x f₀ x₀ →
    ImplementsSolver V (SIVP N (2 ^ f)) (N ^ c) → ∀ r b : ℕ, 1 ≤ r → r ≤ ⌈roundRank ξ c N f x⌉₊ → bitSize (f₀, x₀) ≤ b →
      Rewrites M c d N b (N, r, f₀, x₀) V (roundText (T.thmB i) T.C T.pick N f x f₀ x₀ r)
        (x * f + c * logb 2 N)

/-- P03, proof of Proposition 20.4; nothing is assumed; range of Proposition 20.4, with a given integer `f₀ ≤ N`, which
covers the case in which reductions are composed. The algorithm of the proposition in each rank `r ≤ n`. -/
@[expose] def MoveImplemented [Circuits] (B : Setup) (C' : ℕ) (K' ε' K ε : ℝ) (C : ℕ) (M : Crypto.Prog Empty Empty)
    (d : ℕ) : Prop :=
  ∀ (N n f₀ : ℕ) (f : ℝ) (V : QuantumCircuit G), C ≤ N → C * logb 2 N ≤ f → N / K ≤ n →
    n ≤ K * N → f ≤ f₀ → f₀ ≤ f + 2 → f₀ ≤ N → ImplementsSolver V (SIVP N (2 ^ f)) (N ^ C) →
    ∀ r b : ℕ, 1 ≤ r → r ≤ n → 1 ≤ b →
      Rewrites M C d N b (N, n, f₀, r) V (moveText B C' K' ε' N n f₀ r) ((1 + ε) * (n / N) * f)

/-- Lemma 20.3 with the implementation of its algorithm; nothing is assumed. -/
@[expose] def RoundAndCircuit (i : ℕ) (ξ : ℝ) (A : Both) (M : Crypto.Prog Empty Empty) (d : ℕ) : Prop :=
  InForms G (Round G i ξ A) (RoundImplemented G i ξ M d)

/-- Proposition 20.4, also for all larger constants, with the implementation of its algorithm; nothing is assumed. -/
@[expose] def MoveAndCircuit (K ε : ℝ) (C : ℕ) (A : Both) (M : Crypto.Prog Empty Empty) (d : ℕ) : Prop :=
  Chosen K ε fun B C' K' ε' => InForms G (∀ C₁ ≥ C, Move G B C' K' ε' K ε C₁ A) (MoveImplemented G B C' K' ε' K ε C M d)

end QL.P03

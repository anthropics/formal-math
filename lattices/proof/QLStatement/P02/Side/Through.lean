/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Sis.Through
public import QLStatement.P02.Text.Three.Lwe

/-! TRUSTED. Paper 2, Section 18.3: «Reductions through SIS». -/

public section

namespace QL.P02.End

open Common Real

/-- The hypotheses on the numbers; `α2` is `α²`, which is rational. The bound `m ≤ poly(n)` is not needed. -/
structure ThroughNumbers (C n m q : ℕ) (α2 : ℚ) : Prop where
  two_le : 2 ≤ n
  prime : q.Prime
  many : 2 * n * logb 2 q ≤ m
  pos : 0 < α2
  narrow : √α2 < 1 / (16 * √m)
  wide : C * √(n * m * logb 2 n) ≤ √α2 * q

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-- A program of the quantum machine that is given the circuit, and a classical program that generates circuits with
copies of it, with the exponent of their size. -/
abbrev TwoForms : Type 1 := PolyQuantumProgram × Templater

variable {G} in
/-- If `ε ≥ (C / 2^n)^(1/3)`, as is the case for `ε = 2^(-o(n))` and large `n`, then both programs solve SVP in rank `n`
within `C √(n m lg(n m / ε)) / α`. They follow `A`; `a` holds the numbers. The time is polynomial also in `u`, which is
not told. The machine replaces the gates of `V` by words within `2^(-n-1)`. The templates over `G` carry `A` out
exactly, for every circuit with as many input and output qubits. Each program writes circuits down over its own gates.
-/
@[expose] def SvpThrough [T : TurnsOver] {β : Type} [Enc β] (P : TwoForms) (u : ℕ) (a : β) (V : QuantumCircuit G)
    (C n m : ℕ) (α ε : ℝ) (A : Turns → Alphabet → RatMatrix n n → Printed (Option (QVec n))) : Prop :=
  C ≤ ε ^ 3 * 2 ^ n → ∀ B, HasIndependentColumns B →
    let solved μ := 1 - 2⁻¹ ^ n ≤ (SVP n (C * √(n * m * logb 2 (n * m / ε)) / α)).wins B μ
    let x := ((a, unary V.inputQubits, unary V.outputQubits), B)
    let N := ((bitsOf x).length + u + 2) ^ P.2.exponent
    let y := ((a, V), B)
    (P.1.Untold ∧ P.1.Returns u y solved ∧ P.1.FollowsOver (2⁻¹ ^ (n + 1)) V u y (A T.machine (.of Crypto.Gate) B)) ∧
      P.2.alg.Untold ∧ P.2.alg.Coherent u x V N N solved G ∧
      ∀ D : QuantumCircuit G, D.WellFormed → D.inputQubits = V.inputQubits → D.outputQubits = V.outputQubits →
        P.2.alg.Follows D u x (A T.gates (.of G) B) G

variable {G} in
/-- The same on the machine, for a program to which a host hands `u` in unary. -/
@[expose] def SvpPadded [T : TurnsOver] {β : Type} [Enc β] (Q : PolyQuantumProgram) (u : ℕ) (a : β)
    (V : QuantumCircuit G) (C n m : ℕ) (α ε : ℝ) (A : Turns → Alphabet → RatMatrix n n → Printed (Option (QVec n))) :
    Prop :=
  C ≤ ε ^ 3 * 2 ^ n → ∀ B, HasIndependentColumns B →
    let y := ((unary u, a, V), B)
    (Q.Returns 0 y fun μ => 1 - 2⁻¹ ^ n ≤ (SVP n (C * √(n * m * logb 2 (n * m / ε)) / α)).wins B μ) ∧
      Q.FollowsOver (2⁻¹ ^ (n + 1)) V 0 y (A T.machine (.of Crypto.Gate) B)

/-- P02, in Section 18.3; nothing is assumed. `P` is given a circuit that reads `p` binary digits and solves search LWE
with probability `δ`. `P'` is given a distinguisher with advantage `δ` for samples that are rounded to multiples of
`1/q`, which answers with its first output bit or (`coded`) writes its answer as a solver does; the time is also
polynomial in `q`, and `δ⁵ / (10⁵ (m + 1) q¹²)`, the success probability in `MM11.Proposition410`, takes the place of
`δ`. -/
@[expose] def ThroughSis (P P' : TwoForms) (C : ℕ) : Prop :=
  ∃ (_ : Reals) (_ : Draw.Reals) (_ : MM11.SFT) (_ : ∀ (q : ℕ) [Fact q.Prime], MM11.Kernels q) (_ : Means)
    (_ : Prep.Series) (_ : TurnsOver),
  ∀ (n m q : ℕ) [Fact q.Prime] (α2 δ : ℚ) (V : QuantumCircuit G), ThroughNumbers C n m q α2 → 0 < δ → V.WellFormed →
    (∀ p, δ ≤ (V.solver : RandomFunction _ fun _ => Fin n → ZMod q).finds (uniformLaw _)
      (lweTorusAt m q p √α2) → SvpThrough P (m + p + ⌈1 / δ⌉₊) (n, m, q, p, α2, δ) V C n m √α2 δ fun _ _ B =>
        viaSolver (2 ^ p) 0 α2 (svpThrough n m q α2 δ B)) ∧
    ∀ coded : Bool,
      δ ≤ |RandomFunction.signedAdvantage (bif coded then V.solver else V.decider) (lweRounded n m q √α2)
        (uniformLaw _)| →
      SvpThrough P' (m + q + ⌈1 / δ⌉₊) (n, m, q, coded, α2, δ) V C n m √α2 (MM11.successProb m q δ) fun _ _ B =>
        viaTest δ α2 (fun x => runsP (runCircuit V.inputQubits (bif coded then reading else List.head?) x))
          (svpThrough n m q α2 (MM11.successProb m q δ) B)

end QL.P02.End

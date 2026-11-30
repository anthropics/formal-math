/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Side.Through
public import QLStatement.P03.Text.Two.Better
public import QLStatement.P03.Text.Two.Unitary

/-! TRUSTED. Paper 2, Section 18.3, «Reductions through SIS», for an algorithm that is given as a program. -/

public section

namespace QL.P02.End

open Common Crypto Real

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-- The input of the program of Fact 19.2 if there is no subroutine. -/
abbrev alone (κ u T : ℕ) : List Unit × List Unit × List Unit × Unit × List Unit × List Unit × QuantumCircuit G :=
  (unary κ, unary u, unary T, (), unary 0, unary 0, QuantumCircuit.empty G)

/-- A quantum program for each classical guest, and a number for the exponent of its time. -/
abbrev Forwarder : Type 1 := (Prog Empty Empty → Prog Empty Empty) × ℕ

/-- The time of the host with the guest `M` on the input `x` is polynomial also in `v`. -/
abbrev Forwarder.time (J : Forwarder) (M : Prog Empty Empty) {α : Type} [Enc α] (x : α) (v : ℕ) : ℕ :=
  (bitSize x + v + 2) ^ (J.2 * (M.length.size + 1))

/-- `J` is ONE host for all guests `M`. If `M` computes a circuit `V` in time `(κ + u + T + 2)^d`, then the host, given
these numbers in unary, `a` and a basis, runs `M`, hands `V` and `v a` in unary over to `Q`, and succeeds as `Q` does.
That `Q` behaves in some way, without which `HandsOver` says nothing, is part of `SvpPadded` (`FollowsOver`). -/
@[expose] def HostsFor {β : Type} [Enc β] (v : β → ℕ) (J : Forwarder) (Q : PolyQuantumProgram) (d : ℕ) : Prop :=
  Plugged J.1 ∧ ∀ M κ u T (V : QuantumCircuit G), let N : ℕ := (κ + u + T + 2) ^ d
    DeterministicTime M (alone G κ u T) N (· = V) → ∀ (a : β) n (B : RatMatrix n n) (good : QVec n → Prop) p,
      let x := (alone G κ u T, a, B)
      let y := ((unary (v a), a, V), B)
      (Q.Returns 0 y fun μ => p ≤ μ.prob {o | ∃ z ∈ o, good z}) → QuantumTime (J.1 M) x (J.time M x (v a)) good p ∧
        ∃ room, HandsOver (J.1 M) x Q y (QVec n)
          (P03.shownWith M (.ask (S := P03.callSig _ G) (.inr (alone G κ u T, room))) · (some V))

section
variable (A : PolyOracleProgram) (M : Prog Empty Empty) (J : Forwarder) (d κ u T : ℕ) {I O : Type} [Enc I] [Enc O]
  (𝒪 : RandomFunction I fun _ => O)

/-- The classical or quantum algorithm `A`, told `u`, answers as `𝒪`; its inputs have at most `64 κ` bits, it takes
`A.time κ u` steps of its own and runs circuits of size `T` in all, in the runs that occur. -/
@[expose] def Answers : Prop :=
  ∀ x, (bitsOf x).length ≤ 64 * κ ∧
    let C := QuantumCircuit.empty G; P03.Calling C ⊤ C.law A u x T (· = 𝒪 x)

variable {G}

/-- `V` is the unitary implementation of `A` in Fact 19.2, without calls, and has the outputs of `𝒪`. -/
structure Unfolds (V : QuantumCircuit G) : Prop where
  wf : V.WellFormed
  built : ∃ S Z, P03.Copied S (.empty G) V Z ∧ P03.Imitates (.empty G) S A κ u fun x => ∃ y : I, enc x = enc y
  law : ∀ x s, (V.solver : RandomFunction I fun _ => O) x (some s) = 𝒪 x (some s)

/-- In time polynomial in `κ + u + T` the program `M` computes this circuit, with which `P` and `Q` solve SVP; `Q` is
the form that the host calls. The host `J` with the guest `M` solves SVP in time polynomial also in `v`. -/
@[expose] def SvpAfter [TurnsOver] {β : Type} [Enc β] (P : TwoForms) (Q : PolyQuantumProgram) (v : ℕ) (a : β)
    (C n m : ℕ) (α ε : ℝ) (text : QuantumCircuit G → Turns → Alphabet → RatMatrix n n → Printed (Option (QVec n))) :
    Prop :=
  let N : ℕ := (κ + u + T + 2) ^ d
  DeterministicTime M (alone G κ u T) N fun V => Unfolds A κ u 𝒪 V ∧ SvpThrough P v a V C n m α ε (text V) ∧
    SvpPadded Q v a V C n m α ε (text V) ∧ (C ≤ ε ^ 3 * 2 ^ n → ∀ B, HasIndependentColumns B →
      let x := (alone G κ u T, a, B)
      QuantumTime (J.1 M) x (J.time M x v) ((SVP n (C * √(n * m * logb 2 (n * m / ε)) / α)).IsSolution B) (1 - 2⁻¹ ^ n))

end

/-- The number in the bound for the time, from `(n, m, q, p, α², δ)`. -/
@[expose] def solverBound : ℕ × ℕ × ℕ × ℕ × ℚ × ℚ → ℕ
  | (_, m, _, p, _, δ) => m + p + ⌈1 / δ⌉₊

/-- The same for a distinguisher. -/
@[expose] def testBound : ℕ × ℕ × ℕ × Bool × ℚ × ℚ → ℕ
  | (_, m, q, _, _, δ) => m + q + ⌈1 / δ⌉₊

/-- Nothing is assumed. As `ThroughSis`, for an algorithm `A` that solves search LWE with probability `δ` (programs `J`,
`P`, `Q`) or is a distinguisher with advantage `δ` (programs `J'`, `P'`, `Q'`); `P` and `P'` serve for all circuits. -/
@[expose] def ThroughProgram (A : PolyOracleProgram) (M : Prog Empty Empty) (J J' : Forwarder) (P P' : TwoForms)
    (Q Q' : PolyQuantumProgram) (C d : ℕ) : Prop :=
  ThroughSis G P P' C ∧ HostsFor G solverBound J Q d ∧ HostsFor G testBound J' Q' d ∧
  ∃ (_ : Reals) (_ : Draw.Reals) (_ : MM11.SFT) (_ : ∀ (q : ℕ) [Fact q.Prime], MM11.Kernels q) (_ : Means)
    (_ : Prep.Series) (_ : TurnsOver),
  ∀ (n m q : ℕ) [Fact q.Prime] (α2 δ : ℚ) (κ u T : ℕ), ThroughNumbers C n m q α2 → 0 < δ →
    (∀ p (𝒪 : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m n) fun _ => Fin n → ZMod q), Answers G A κ u T 𝒪 →
      δ ≤ 𝒪.finds (uniformLaw _) (lweTorusAt m q p √α2) →
      SvpAfter (G := G) A M J d κ u T 𝒪 P Q (m + p + ⌈1 / δ⌉₊) (n, m, q, p, α2, δ) C n m √α2 δ fun _ _ _ B =>
        viaSolver (2 ^ p) 0 α2 (svpThrough n m q α2 δ B)) ∧
    ∀ 𝒪 : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Bool, Answers G A κ u T 𝒪 →
      δ ≤ |𝒪.signedAdvantage (lweRounded n m q √α2) (uniformLaw _)| →
      SvpAfter (G := G) A M J' d κ u T 𝒪 P' Q' (m + q + ⌈1 / δ⌉₊) (n, m, q, true, α2, δ) C n m √α2
        (MM11.successProb m q δ) fun V _ _ B => viaTest δ α2 (fun x => runsP (runCircuit V.inputQubits reading x))
          (svpThrough n m q α2 (MM11.successProb m q δ) B)

end QL.P02.End

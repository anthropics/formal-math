/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Guest.Plugged
public import QLStatement.Base.Model.Trim
public import QLStatement.Base.Tie.Guest.Called
public import QLStatement.Base.Tie.Guest.HandOver
public import QLStatement.P03.Data.Solvers
public import QLStatement.P03.Text.Two.Ranks
public import QLStatement.Base.Tie.Given.Made

/-! TRUSTED. Paper 3, Section 21: the programs that write circuits. The numbers are those for `c = κ` and `ε = 2/κ`;
`C` is the constant of Proposition 20.4. -/

public section

namespace QL.P03

open QL.Common Alg Real

section
variable (κ C n₀ n f j : ℕ)

/-- The least integer that is at least the bound for `f''`. -/
@[expose] def nextF : ℕ :=
  max (((κ - 1) * f + Nat.clog 2 (n ^ (2 * κ ^ 3)) + κ - 1) / κ) (Nat.clog 2 (n ^ (4 * κ * C)))

/-- `f^(j)` -/
@[expose] def seqF : ℕ := (nextF κ C n)^[j] ((n + 1) / 2)

/-- The number `I` of steps, less one. -/
@[expose] def stepsF : ℕ := κ * Nat.clog 2 n

/-- A bound for the sum of the coefficients of `lg n`. -/
@[expose] def coefF : ℕ := 2 * κ ^ 3 + 4 * κ * (C + 1)

/-- The rank from which on the iteration is used. -/
@[expose] def largeF : ℕ := n₀ + 1000 + 36 * coefF κ C ^ 2

/-- The exponent `f₁ = max f ⌈C lg n⌉`. -/
@[expose] def liftedExp : ℕ := max f (Nat.clog 2 (n ^ C))

end

variable {G : Type} [Gates G] [Enc G] {ι α β X : Type} [Enc ι] [Enc α] [Enc β] [Enc X]

/-- Calls of a given program with inputs in `X`, which writes a circuit into a given number of words. -/
abbrev callSig (X G : Type) [Gates G] : Interface := noInterface ⊞ bigSig (X × UnaryNumber) fun _ => QuantumCircuit G

/-- The executions of `t` in which the calls are runs of `A`. -/
@[expose] def shownWith (A : Crypto.Prog Empty Empty) (t : Alg (callSig X G) β) : Behavior (Sight .empty) β :=
  t.Shown (Display.plain.add (.program A X (QuantumCircuit G)))

/-- On the input `x` the program `S` executes `t`; the calls are runs of `A`. -/
@[expose]
def Enacts (S A : Crypto.Prog Empty Empty) (x : α) (t : Alg (callSig X G) β) : Prop := BehavesOn ⊤ S x (shownWith A t)

variable (room : ℕ → ℕ → ℕ)

/-- The given program is run on `ι`, `b` and `𝒱`, and its output is recorded. -/
@[expose] def rewrite (i : ι) (b : ℕ) (V : QuantumCircuit G) :
    Alg (callSig (ι × List Unit × QuantumCircuit G) G) (QuantumCircuit G) :=
  (ask (S := callSig _ G) (.inr ((i, unary b, V), ⟨room b V.size⟩))).bind (.step (α := QuantumCircuit G) [21, 1, 1])

/-- The same for one of two programs, which the given program chooses by `k`. -/
@[expose] def rewriteBy (k : Bool) (i : ι) (b : ℕ) (V : QuantumCircuit G) :
    Alg (callSig (Bool × (ι × List Unit × QuantumCircuit G) × UnaryNumber) G) (QuantumCircuit G) :=
  let r := UnaryNumber.mk (room b V.size)
  (ask (S := callSig _ G) (.inr ((k, (i, unary b, V), r), r))).bind (.step (α := QuantumCircuit G) [21, 1, 2])

variable (G X) in
/-- `F M` is one host for all pairs of programs: it runs them in frames of their own and cannot read their texts. Given
`k`, an input and a number of words, it writes what `M k` writes. -/
@[expose] def Switches (F : (Bool → Crypto.Prog Empty Empty) → Crypto.Prog Empty Empty) : Prop := ∀ M k,
  Plugged (fun B => F (Function.update M k B)) ∧ ∀ (q : X × UnaryNumber) (T : ℕ) (ok : QuantumCircuit G → Prop),
    DeterministicTime (M k) q.1 T (fun U => ok U ∧ bitSize U < 64 * q.2.n) → ∃ T' : ℕ,
    DeterministicTime (F M) (k, q) T' ok

/-- The registers are cut to inputs of size `b` and their solutions within the factor `2^n`, and idle qubits are
omitted. -/
@[expose] def shorten (n b : ℕ) (V : QuantumCircuit G) : QuantumCircuit G := (V.resize b (64 * (b + n) ^ 3)).trim

/-- The same for the output register only. -/
@[expose] def shortenOutput (n b : ℕ) (V : QuantumCircuit G) : QuantumCircuit G :=
  (V.resize V.inputQubits (64 * (b + n) ^ 3)).trim

variable (κ C : ℕ)

section
variable (par : ℕ × ℕ → ℕ × ℕ) (move : ℕ → ℕ → ℕ → ℕ → QuantumCircuit G → QuantumCircuit G)

/-- One step of the iteration. The given program is the reduction, which has the parameters `par (n, f')`;
`move n₁ f₁ n b` writes the implementation of the algorithm of Proposition 20.4. -/
@[expose] def stepText (n f b : ℕ) (V : QuantumCircuit G) :
    Alg (callSig ((ℕ × ℕ) × List Unit × QuantumCircuit G) G) (QuantumCircuit G) := do
  let p ← .step [21, 2, 1] ((par (n, f)).1, liftedExp C (par (n, f)).1 (par (n, f)).2)
  let V₁ ← rewrite room (n, f) (p.1 ^ C + bitSize (n, f)) V
  .step [21, 2, 2] (move p.1 p.2 n b V₁)

/-- The iteration, with `φ = φ₁(n)` and `𝒱₀ = lll`. -/
@[expose] def iteration (φ : ℕ) (lll : QuantumCircuit G) (n b : ℕ) :
    Alg (callSig ((ℕ × ℕ) × List Unit × QuantumCircuit G) G) (QuantumCircuit G) := do
  let V₀ ← .step [21, 2, 3] lll
  let V₀ ← .step [21, 2, 7] (shortenOutput n φ V₀)
  let s ← forEach (.range (stepsF κ n)) ((n + 1) / 2, V₀) fun _ s => do
    let V ← stepText room C par move n s.1 φ s.2
    let f ← .step [21, 2, 4] (nextF κ C n s.1)
    let V ← .step [21, 2, 5] (shortenOutput n φ V)
    return (f, V)
  let V ← stepText room C par move n s.1 b s.2
  .step [21, 2, 8] (shortenOutput n b V)

end

/-- Queries for SIVP in rank `n`. -/
abbrev SivpQuery (n : ℕ) : Interface := Ask (RatMatrix n n) fun _ => Fin n → RatVector n

/-- The LLL algorithm as a solver for SIVP. -/
@[expose] noncomputable def lllSivp {n : ℕ} (B : RatMatrix n n) : Alg noInterface (Option (Fin n → RatVector n)) :=
  (lllText (colGram B)).bind fun U => some <$> .step [21, 2, 6] (B * U.transpose.map ((↑) : ℤ → ℚ)).col

variable [Gates.Matrices G] (n₀ d : ℕ)

/-- `U` is the unitary implementation of `P` for the instances of size at most `b`, written out with copies of `V`,
whose registers are cut to inputs of size `s` and their solutions within the factor `2^g`. -/
@[expose] def MadeOf {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (U V : QuantumCircuit G) (s g : ℕ)
    (P : ∀ x, Printed (Option (O x))) (inst : I → Prop) (b : ℕ) : Prop :=
  U.Made (implementation P fun x => inst x ∧ bitSize x ≤ b) (shorten g s V)

/-- On the input `x` the program `M` writes a circuit that is `ok`. -/
@[expose] def Returns (M : Crypto.Prog Empty Empty) (x : α) (ok : QuantumCircuit G → Prop) : Prop :=
  ∃ T : ℕ, DeterministicTime M x T ok

section
variable (G) {I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] (dom : ι → ℕ → Prop)
  (P : ∀ i, Search (I i) (O i)) (S : Crypto.Prog Empty Empty)

/-- Assumes nothing but the two reductions. «Such reductions can be composed»: `S` runs `M true` and then `M false`,
which has `φ(b) = (b + 2)^e`, through the switch `F`; the outputs fit the words that are provided. -/
@[expose] def Composed (F : (Bool → Crypto.Prog Empty Empty) → Crypto.Prog Empty Empty)
    (M : Bool → Crypto.Prog Empty Empty) (e : ℕ) : Prop :=
  Switches G (ι × List Unit × QuantumCircuit G) F ∧ ∃ room room', ∀ i b (V : QuantumCircuit G), dom i b →
    ImplementsSolver V (P i) ((b + 2) ^ d) →
      let b' := (b + 2) ^ e + b
      Enacts S (F M) (i, unary b, V) ((rewriteBy room' true i b' V).bind (rewriteBy room false i b)) ∧
      Returns (M true) (i, unary b', V) fun U : QuantumCircuit G => bitSize U < 64 * room' b' V.size ∧
        Returns (M false) (i, unary b, U) fun U' : QuantumCircuit G => bitSize U' < 64 * room b U.size

/-- `S` writes a circuit that is made from `𝒱` as `R` says. The mark stands for the running text of Section 21. -/
@[expose] def WritesMade (R : ι → ℕ → QuantumCircuit G → QuantumCircuit G → Prop) : Prop :=
  ∃ U : ι → ℕ → QuantumCircuit G → QuantumCircuit G, ∀ i b V, dom i b → ImplementsSolver V (P i) ((b + 2) ^ d) →
    Enacts (X := Bool) (G := G) S .nil (i, unary b, V) (.step [21, 4, 1] (U i b V)) ∧ R i b V (U i b V)

end

variable (G) in
/-- The hypothesis of Theorem 21.2 with its programs: `M` computes `n` and `f`, `M'` is the reduction. -/
structure ImprovesWith (ε c : ℝ) (n₀ : ℕ) (n f : ℕ × ℕ → ℕ) (M : Crypto.Prog Empty Empty) (C : ℕ)
    (M' : Crypto.Prog Empty Empty) (d : ℕ) : Prop where
  par : FPBy M C (fun i : Subtype (InStep c n₀) => i.1) fun i => (n i, f i)
  range : ∀ i, InStep c n₀ i → i.1 / c ≤ n i ∧ n i ≤ c * i.1 ∧ f i ≤ (1 - ε) * (n i / i.1) * i.2 + c * logb 2 i.1
  red : NearLinearReduction G (InStep c n₀) (fun i => SIVP (n i) (2 ^ f i)) (fun i => SIVP i.1 (2 ^ i.2)) M' d

variable (par : ℕ × ℕ → ℕ × ℕ) (move : ℕ → ℕ → ℕ → ℕ → QuantumCircuit G → QuantumCircuit G) (e : ℕ)
  (M' : Crypto.Prog Empty Empty)

/-- «One step of the iteration», in rank `n`, with `φ₁(n) = (2 n + 4)^d` and `φ₁(b) = (b + 2)^e`: the program `S` calls
the reduction `M'` and applies Proposition 20.4 to the circuit that `M'` returns. -/
@[expose] def StepRuns [Invert.Methods] [Circuits] (T : Setup) (C' : ℕ) (K ε : ℝ) (S : Crypto.Prog Empty Empty)
    (n : ℕ) : Prop :=
  ∀ f b (V : QuantumCircuit G), InStep κ n₀ (n, f) → n ≤ b → ImplementsSolver V (SIVP n (2 ^ f)) ((2 * n + 4) ^ d) →
    let x := ((UnaryNumber.mk n, UnaryNumber.mk f), unary b, V)
    let N : ℕ := (b + 2) ^ e * (V.size + 1) * (V.size.log2 + 2) ^ e
    let n₁ := (par (n, f)).1
    let f₁ := liftedExp C n₁ (par (n, f)).2
    (DeterministicTime S x N fun U : QuantumCircuit G => ImplementsSolver U (SIVP n (2 ^ nextF κ C n f)) b ∧
      U.gates.length ≤ (b + 2) ^ e * (1 + V.gates.length)) ∧
    Enacts S M' x (stepText room C par move n f b V) ∧
    Returns M' ((n, f), unary (n₁ ^ C + bitSize (n, f)), V) fun V₁ =>
      (move n₁ f₁ n b V₁).Made ((moveText T C' K ε n₁ n f₁ n).box b) (shorten f₁ (n₁ ^ C) V₁)

/-- Given the basis `B`, the quantum program `P` executes the iteration for inputs of size `b = (|B| + 2)^k`, with
calls of the reduction `M'`. Then it behaves as `Q` does on `B` and the circuit `𝒱_I` that results; `Q` executes `A`
with `𝒱_I`. -/
@[expose] def Iterates (k : ℕ) (lll : QuantumCircuit G) {n : ℕ} (P : Crypto.Prog Empty Empty) (Q : PolyQuantumProgram)
    (B : RatMatrix n n) (A : Printed (Option β)) : Prop := ∃ V : QuantumCircuit G,
  HandsOver P B Q (B, V) β
    (shownWith M' (iteration room κ C par move ((2 * n + 4) ^ d) lll n ((bitSize B + 2) ^ k)) · (some V)) ∧
    Q.FollowsOver (2⁻¹ ^ bitSize B) V 0 (B, V) A

variable (G) in
/-- «In ranks below a constant, SIVP and SVP can be solved exactly in polynomial time»: given the basis `B`, the program
`P` shows no event and then behaves as `Q`, which records and returns `y`. -/
@[expose] def Records {n : ℕ} (P : Crypto.Prog Empty Empty) (Q : PolyQuantumProgram) (B : RatMatrix n n)
    (y : β) : Prop :=
  ∃ (V : QuantumCircuit G) (bd : RatMatrix n n → ℕ),
    HandsOver P B Q (B, V) β ∧ Q.FollowsOver (2⁻¹ ^ bitSize B) V 0 (B, V)
    (.asking (O := fun _ => Fin n → RatVector n) bd (.step [21, 2, 0] (some y)))

end QL.P03

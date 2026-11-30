/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Distance
public import QLStatement.Base.Registers.Qubits
public import QLStatement.Base.Tasks.Basic
public import QLStatement.Base.Tie.Circuit.Computed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QLStatement.Base.Math.Approx

/-! TRUSTED; no machine here. Paper 1: rotations and phase shifts (Fact A.10 (b)), the preparation of a state qubit by
qubit (proof of Lemma A.11), and the Fourier transform (Construction B.1, operation 4). -/

public section

namespace QL.OneQubit

open Matrix Real

/-! ## Words in the gates H, T and T⁻¹ -/

/-- The gates H, T and T⁻¹. -/
inductive Letter
  | h
  | t
  | tInv
  deriving @[expose] DecidableEq

/-- The operator of a gate. -/
@[expose] noncomputable def Letter.op : Letter → Matrix (ZMod 2) (ZMod 2) ℂ
  | h => Ket.had
  | t => diagonal fun x => if x = 0 then 1 else Complex.exp (π / 4 * .I)
  | tInv => diagonal fun x => if x = 0 then 1 else Complex.exp (-(π / 4 * .I))

/-- The operator of a word; the first letter is applied first. -/
@[expose] noncomputable def wordOp (w : List Letter) : Matrix (ZMod 2) (ZMod 2) ℂ := w.foldl (fun A g => g.op * A) 1

end QL.OneQubit

namespace QL

open Matrix Real Staged

/-! ## Rotations and phase shifts -/

/-- Convention A.9, Distances: the unitary operator `U` with ancillas `N` is within `δ` of `U₀`. The global phase that
the convention allows is not in this notion: a statement that needs it multiplies `U₀`. -/
@[expose] def Approximates {A N : Type} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N] [Zero N]
    (U : Matrix (A × N) (A × N) ℂ) (U₀ : Matrix A A ℂ) (δ : ℝ) : Prop :=
  Ket.IsUnitary U ∧ ∀ φ, stateDistance (U *ᵥ besideZero φ) (besideZero (U₀ *ᵥ φ)) ≤ δ * stateNorm φ

open OneQubit in
open scoped Matrix.Norms.L2Operator in
/-- What the paper leaves open: the words of [vMW12, Theorem 4.3] for the factor `b` in Fact A.10 (b), within
`2^(-e) / (2 j)` of the operator `U` up to a phase; approximations of angles, roots and `exp (-π x)`. The same letters
serve all sets of gates: on the machine H and T are gates and T⁻¹ is the seventh power of T; over a set of Definition
A.8, T is a product of NOT gates and of gates `diag(1, 1, 1, e^(2πi/16))` on one more qubit. -/
class Means where
  /-- `U` is the rotation by half the angle `2π 2^b / 2^j` -/
  half (e j b : ℕ) : List Letter
  /-- `U` is `diag (e^(iα), 1)`, where `α = 2π 2^b / 2^j` -/
  turn (e j b : ℕ) : List Letter
  half_spec : ∀ e j b, b < j → let α := π * (2 ^ b / 2 ^ j)
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖Ket.rot (cos α) (sin α) - c • wordOp (half e j b)‖ ≤ 2⁻¹ ^ e / (2 * j)
  turn_spec : ∀ e j b, b < j → ∃ c : ℂ, ‖c‖ = 1 ∧
    ‖diagonal (fun x => if x = 0 then Complex.exp (2 * π * .I * (2 ^ b / 2 ^ j)) else 1) - c • wordOp (turn e j b)‖ ≤
      2⁻¹ ^ e / (2 * j)
  angle : ∀ p : ℚ, HasApp (arcsin √p / (2 * π))
  root : ∀ x : ℚ, HasApp √x
  gauss : ∀ x : ℚ, HasApp (exp (-π * x))

/-- The ancilla qubit of the phase shifts. -/
abbrev Spare : Type := Bits 1

/-- The weight of the `r`-th window of length `2^d`. -/
@[expose] def partialSum (ω : ℕ → ℚ) (d r : ℕ) : ℚ := ∑ u ∈ Finset.range (2 ^ d), ω (r * 2 ^ d + u)

namespace ByBits

/-- The first `j` binary digits of `θ` modulo `1`. -/
@[expose] def turnDigits (j : ℕ) (θ : ℚ) : Bits j := .ofNat j (⌊θ * 2 ^ j⌋ % 2 ^ j).toNat

/-- `U X U⁻¹ X`, where `X` is the NOT gate that is controlled by the bit `c` and `W` is the word for `U`. The qubit is
seen before and after each `X`, like every register in its written form (`Holding`): the code of a residue modulo 2
stands on this qubit and on further qubits of fixed content, on which nothing acts. -/
@[expose] noncomputable def twisted (W : List OneQubit.Letter) (c : ZMod 2) : Staged (ZMod 2) (ZMod 2) :=
  let X := holds enc ⨾ writes (· + c) id
  X ⨾ (step (OneQubit.wordOp W)).adj ⨾ X ⨾ step (OneQubit.wordOp W)

variable [Means]

/-- Fact A.10 (b): the rotation of a qubit by `2π k / 2^j` within `2^(-e)`; each bit of `k` controls a rotation by a
fixed angle. The ancilla qubit of the phase shifts is idle. -/
@[expose] noncomputable def rotateBy (e j : ℕ) (k : Bits j) : Staged (ZMod 2 × Spare) (ZMod 2 × Spare) :=
  rounds j fun b => onFst fun _ => twisted (Means.half e j b) (k b)

/-- Fact A.10 (b): the phase shift by `2π k / 2^j` in the same way, on the ancilla qubit, controlled by a further bit
`c`. -/
@[expose] noncomputable def shiftBy (e j : ℕ) (k : Bits j) (c : ZMod 2) : Staged Spare Spare :=
  rounds j fun b => through (· 0) (twisted (Means.turn e j b) (k b * c))

variable (q : ℕ)

/-- The rotation of a qubit by the angle `2π θ`, which is computed to `q + 1` places; the gates add an error of at most
`2^(-q)`. -/
@[expose] noncomputable def rotation (θ : ℚ) : Staged (ZMod 2 × Spare) (ZMod 2 × Spare) :=
  given (turnDigits (q + 1) θ) (rotateBy q (q + 1))

/-- The phase shift by the angle `2π θ`, in the same way. -/
@[expose] noncomputable def phaseShift (θ : ℚ) : Staged Spare Spare :=
  given (turnDigits (q + 1) θ) fun k => shiftBy q (q + 1) k 1

/-- An approximation to `j` places of the angle whose sine has the square `p`, in full turns; it is `0` for `p = 0`. -/
@[expose] noncomputable def turnsOf (j : ℕ) (p : ℚ) : ℚ := if p = 0 then 0 else app _ (h := Means.angle p) j

/-- The method of [GR02], where `f d r` is the weight of the `r`-th window of length `2^d`. For `d = g - 1, …, 0`, with
the content `r` of the higher qubits: the weights of the `r`-th window of length `2^(d + 1)` and of its right half are
computed, and the qubit `d` is rotated by the angle whose sine has their quotient as its square (`x / 0 = 0`),
with the precision `q` of `rotation`. -/
@[expose] noncomputable def qubitByQubit (g : ℕ) (f : ℕ → ℕ → ℚ) : Staged (Bits g × Spare) (Bits g × Spare) :=
  rounds g fun b => tidy <| through (fun x => (Function.update x.1 b.rev 0, x.1 b.rev, x.2)) <| onSnd fun x =>
    let r := Bits.val x / 2 ^ (b.rev.1 + 1)
    given (f b.rev (2 * r + 1), f (b.rev + 1) r) fun s => rotation q (turnsOf (q + 1) (s.1 / s.2))

/-! ## The Fourier transform over `(ℤ/2^l)^J` (Construction B.1, operation 4) -/

variable {l : ℕ} {J : Type} [Fintype J] [Enumeration J]

/-- The phase of the digit `a` of the coordinate `i` is shifted by `-2π k / 2^(a + 1)`, where `k` has the lower digits;
`x a i` is the digit `a` of the coordinate `i`. -/
@[expose] noncomputable def shiftByLower [Enc J] (e : ℕ) (a : Fin l) (i : J) :
    Staged ((Fin l → J → ZMod 2) × Spare) ((Fin l → J → ZMod 2) × Spare) :=
  tidy <| onSnd fun x => (given (.ofNat _ (Bits.val (x · i) % 2 ^ a.1)) fun k => shiftBy e (a + 1) k (x a i)).adj

section
variable {N : Type} (shift : Fin l → J → Staged ((Fin l → J → ZMod 2) × N) ((Fin l → J → ZMod 2) × N))

/-- Hadamard gates on the digits `a`, then the phase shifts `shift a i`, coordinate by coordinate. -/
@[expose] noncomputable def fourierDigit (a : Fin l) : Staged ((Fin l → J → ZMod 2) × N) ((Fin l → J → ZMod 2) × N) :=
  (onFst fun _ => through (fun x => (Function.update x a 0, x a)) <| onSnd fun _ =>
    .step (.of fun y x => ∏ i, Ket.had (y i) (x i))) ⨾
  rounds (Enumeration.card J) fun t => shift a (Enumeration.equiv J t)

/-- The digits from the highest to the lowest; then their order is reversed. -/
@[expose] noncomputable def fourierBy : Staged ((J → ZMod (2 ^ l)) × N) ((J → ZMod (2 ^ l)) × N) :=
  through (fun x => (fun (a : Fin l) i => Bits.ofNat l (x.1 i).val a, x.2)) <|
    (rounds l fun s => fourierDigit shift s.rev) ⨾ map fun x => (x.1 ∘ Fin.rev, x.2)

end

/-- The phase shifts are those of Fact A.10 (b), with the total error `2^(-q)` for each digit. -/
@[expose] noncomputable def fourierTransform (l : ℕ) (J : Type) [Fintype J] [Enumeration J] [Enc J] :
    Staged ((J → ZMod (2 ^ l)) × Spare) ((J → ZMod (2 ^ l)) × Spare) :=
  fourierBy (shiftByLower (q + Nat.clog 2 (Enumeration.card J)))

end ByBits

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Chain

/-! TRUSTED; no machine here. Paper 3, Fact A.3: the circuit of amplitude estimation. -/

public section

namespace QL.AE

open Matrix Staged

/-- The register of the `l` further qubits. -/
abbrev Ctl (l : ℕ) : Type := Fin 1 → ZMod (2 ^ l)

/-- The sign `-1` on the basis states with `c`: this condition is computed into an ancilla qubit, which passes a
Hadamard, a NOT and a Hadamard gate, and is uncomputed. -/
@[expose] noncomputable def reflection {X : Type} [Enc X] (c : X → Bool) : Staged X X :=
  let mark (x : X) : ZMod 2 × X := (bif c x then 1 else 0, x)
  let compute := writes mark (·.1)
  tidy (settled (compute ⨾ beside (step Ket.had ⨾ map (· + 1) ⨾ step Ket.had)) ⨾ compute.adj)

/-- An ancilla qubit is flipped if the register is in the state `zero`, serves `C`, and is flipped back. -/
@[expose] noncomputable def tested {X W : Type} [DecidableEq W] (zero : W) (C : Staged (X × Bool) (X × Bool)) :
    Staged (X × (Fin 1 → W)) (X × (Fin 1 → W)) :=
  let test := map fun p : (X × Bool) × (Fin 1 → W) => ((p.1.1, p.1.2 ^^ decide (p.2 0 = zero)), p.2)
  settled (beside (map (·, false)) ⨾ test ⨾ beside (holds (enc ·.2) ⨾ C) ⨾ test) ⨾ beside (map (·, false)).adj

/-- The Fourier transform over `ℤ/Tℤ`, `T = 2^l`: Hadamard gates and controlled phase shifts, each within `2^(-e)`. -/
@[expose] noncomputable def fourier [P02.Turns] (e l : ℕ) : Staged (Ctl l × P02.Further) (Ctl l × P02.Further) :=
  ByBits.fourierBy (P02.shiftDigit e)

variable {S W N : Type} {l : ℕ} (A : Staged (S × (Fin 1 → W)) (S × (Fin 1 → W))) (s₀ : S)

/-- All registers. -/
abbrev All (l : ℕ) (N S W : Type) : Type := ((Ctl l × N) × S) × (Fin 1 → W)

/-- One copy of `𝒜`, one of its inverse, and the two reflections `R` and `R₀`. -/
@[expose] noncomputable def iteration (R R₀ : Staged (All l N S W) (All l N S W)) :
    Staged (All l N S W) (All l N S W) :=
  R ⨾ guided (fun _ => A.adj) ⨾ R₀ ⨾ guided fun _ => A

/-- The Fourier transform `F`, which may use further qubits `N`, and `𝒜`; `2^b` iterations with the reflections `R b`
and `R₀ b` for each qubit `b < l`; the inverse of `F`. -/
@[expose] noncomputable def frame [Zero N] (F : Staged (Ctl l × N) (Ctl l × N))
    (R R₀ : ℕ → Staged (All l N S W) (All l N S W)) : Staged (Unit × (Fin 1 → W)) (All l N S W) :=
  beside (map (fun _ => ((0, 0), s₀)) ⨾ onFst fun _ => F) ⨾ guided (fun _ => A) ⨾
    iter (S := fun _ => _) (fun b => iter (S := fun _ => _) (fun _ => iteration A (R b) (R₀ b)) (2 ^ b)) l ⨾
    beside (onFst fun _ => F.adj)

variable [DecidableEq S] [Enc S] [DecidableEq W] [Enc N] (zero : W) (good : S → Bool)

/-- The reflection about the states in which the fixed qubit is `|0⟩`, controlled by the qubit `b`. -/
@[expose] noncomputable def aboutBad (b : ℕ) : Staged (All l N S W) (All l N S W) :=
  beside (reflection fun x => (x.1.1 0).val.testBit b && good x.2)

/-- The reflection about `|0⟩`, controlled by the qubit `b`. -/
@[expose] noncomputable def aboutZero (b : ℕ) : Staged (All l N S W) (All l N S W) :=
  tested zero (reflection fun x => (x.1.1.1 0).val.testBit b && !(decide (x.1.2 = s₀) && x.2))

/-- P03 Fact A.3. The outcome is `y ∈ ℤ/Tℤ`, `T = 2^l`. -/
@[expose] noncomputable def circuit [Zero N] (F : Staged (Ctl l × N) (Ctl l × N)) : Caller W 1 (ZMod (2 ^ l)) :=
  .born (frame A s₀ F (aboutBad good) (aboutZero s₀ zero)) fun x => x.1.1 0

end QL.AE

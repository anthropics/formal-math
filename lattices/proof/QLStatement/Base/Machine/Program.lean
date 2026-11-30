/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Problem
public import PaperDefs.P01.Notions
public import PaperDefs.Common.Circuits
public import PaperDetails.P01.ZeroError

/-! TRUSTED. A quantum algorithm is ONE program of the machine of `CryptoDefs.Foundations` with no oracle
(`PaperDefs/Common/Programs`). A run starts on no qubit and takes those that it needs. Its steps are its cost
(`Outcome.cost`), which counts the text, the numbers told and the qubits taken. Here: bounds for all inputs, and
rational matrices in memory. -/

public section

namespace QL

open Crypto

/-- Told `ps`: every branch halts within `T`, on every input; at most `N` qubits are ever held. -/
@[expose] def HaltsWithin (A : Prog Empty Empty) (ps : List ℕ) (N T : ℕ) : Prop :=
  A.Uses Arity.empty ps { time := T, qubits := N }

open Filter Topology in
/-- Las Vegas, with no bound on the qubits held at one time. -/
structure LasVegasIn (A : Prog Empty Empty) (ps : List ℕ) (input : List Word) (N : ℝ) {m : ℕ}
    (good : BitVec m → Prop) : Prop where
  terminates : Tendsto (fun T => outputWeight A ps T input fun _ : BitVec m => True) atTop (𝓝 1)
  correct : ∀ T, ∀ r ∈ runs A ps T input m, r.weight ≠ 0 → good r.out
  steps : ∀ T, Prog.haltedPayoff (fun r => r.cost) (runs A ps T input m) ≤ N

/-! ## Matrices in memory

ONE total function reads a bit word as a matrix, for inputs and for outputs. An entry takes `κ` machine words, two's
complement, low word first; entries stand row after row. -/

/-- The number of bits of an `r × c` integer matrix with `κ` machine words an entry: `64 κ r c`. -/
abbrev matrixBits (κ r c : ℕ) : ℕ := wordBits * κ * (r * c)

/-- The bit words that spell such a matrix. -/
abbrev MatrixInMemory (κ r c : ℕ) : Type := BitVec (matrixBits κ r c)

/-- The matrix that `x` spells: entry `(i, j)` is block `c i + j` of `64 κ` bits, in two's complement. -/
@[expose] def MatrixInMemory.mat {κ r c : ℕ} (x : MatrixInMemory κ r c) : Matrix (Fin r) (Fin c) ℤ :=
  Matrix.of fun i j => (blocks x (finProdFinEquiv (i, j))).toInt

/-- A rational matrix: the numerators, then the denominators. -/
abbrev RatWord (κ r c : ℕ) : Type := MatrixInMemory κ r c × MatrixInMemory κ r c

/-- The matrix it spells; an entry with the denominator `0` is `0`. -/
@[expose] def RatWord.mat {κ r c : ℕ} (x : RatWord κ r c) : Matrix (Fin r) (Fin c) ℚ :=
  Matrix.of fun i j => (x.1.mat i j : ℚ) / x.2.mat i j

/-- Its machine words. -/
@[expose] def RatWord.words {κ r c : ℕ} (x : RatWord κ r c) : List Word := toWords x.1 ++ toWords x.2

end QL

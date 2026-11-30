/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Logarithm
public import QLStatement.Base.Tasks.Gram
public import QLStatement.Base.Tie.Circuit.Gates
public import QLStatement.Base.Tie.Circuit.Hadamard

/-! TRUSTED; no machine here. Paper 1, Lemma A.11: the circuit for Gaussian states. -/

public section

namespace QL

open Staged ByBits

variable {m : ℕ}

/-- `kᵢ`, for `σ = sᵢ² ≥ a²`: the integer with `sᵢ / 2^kᵢ ∈ [a, 2a)`. -/
@[expose] def kleinExp (σ aSq : ℚ) : ℕ := Nat.log 4 ⌊σ / aSq⌋₊

/-- For `a² > 0` and `x > 1`, the least `n₀ ≥ 2` with `(n₀ - 2)² ≥ 4 a² ⌈lg x⌉`; in Step 2, `x = 8 / η²`. -/
@[expose] def kleinHalf (aSq x : ℚ) : ℕ := Nat.sqrt (⌈4 * aSq * ceilLog x⌉₊ - 1) + 3

/-- `(y + c')² / σ'` for the `t`-th integer `y = t - n₀ + 1 - ⌊c'⌋` of the window. -/
@[expose] def kleinArg (n₀ : ℕ) (σ' c' : ℚ) (t : ℕ) : ℚ := ((t : ℚ) - n₀ + 1 - ⌊c'⌋ + c') ^ 2 / σ'

/-- The rational number that replaces `ρ_{s'}(y + c')` on the window. -/
@[expose]
def kleinWeight (w : ℚ → ℚ) (n₀ : ℕ) (σ' c' : ℚ) (t : ℕ) : ℚ := if t < 2 * n₀ then w (kleinArg n₀ σ' c' t) else 0

/-- `cᵢ(z_{i+1}, …, z_m)`, with `e_z = ∑ᵢ (zᵢ + cᵢ) ẽᵢ`. -/
@[expose] def kleinCenter (G : Matrix (Fin m) (Fin m) ℚ) (z : Fin m → ℤ) (i : Fin m) : ℚ := ∑ j, gsMu G j i * z j

/-- A number of bits, with the sign, that holds every coordinate in the support. -/
@[expose] def kleinWidth (m K n₀ : ℕ) : ℕ := (m + 1) * (K + 2) + n₀ + 1

namespace Klein

/-! ## One coordinate, for a window of `2 n₀` integers with the weights `ω` (A.11 and Appendix E) -/

/-- The registers of `z`, `uᵢ` and `yᵢ`; the last holds the position of `yᵢ` in its window. -/
abbrev Regs (m K w d : ℕ) : Type := (Fin m → ZMod (2 ^ w)) × Bits K × Bits d

section
variable {K w d : ℕ} (n₀ q : ℕ) (ω : ℚ → ℚ) (aSq : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (i : Fin m)

/-- `sᵢ²`, from it `kᵢ` and `sᵢ'²`, and the coefficients `μ_{ji}` of the linear function `cᵢ`. -/
@[expose] def numbers : ℕ × ℚ × (Fin m → ℚ) :=
  let σ := sSq / gsSq G i
  let k := kleinExp σ aSq
  (k, σ / 4 ^ k, fun j => gsMu G j i)

variable (k : ℕ) (μ : Fin m → ℚ)

/-- `cᵢ`, from the coefficients `μ j = μ_{ji}` and the coordinates prepared before. -/
@[expose] def shift (z : Fin m → ZMod (2 ^ w)) : ℚ := ∑ j, μ j * (z j).valMinAbs

/-- `cᵢ' = (cᵢ + uᵢ) / 2^kᵢ`, for `k = kᵢ`. -/
@[expose] def offset (c : ℚ) (u : ℤ) : ℚ := (c + u) / 2 ^ k

/-- `zᵢ = 2^kᵢ yᵢ + uᵢ`, from `cᵢ'` and the contents of the registers. -/
@[expose] def entry (c' : ℚ) (x : Regs m K w d) : ℤ := 2 ^ k * (Bits.val x.2.2 - n₀ + 1 - ⌊c'⌋) + Bits.val x.2.1

/-- `zᵢ` is computed … -/
@[expose] def write (c' : ℚ) (x : Regs m K w d) : Regs m K w d := (x.1 + Pi.single i (entry n₀ k c' x : ZMod _), x.2)

/-- The bits of `zᵢ mod 2^kᵢ` are added to the register of `uᵢ`. -/
@[expose] def low (x : Regs m K w d) : Bits K := x.2.1 + Bits.ofNat _ ((x.1 i).valMinAbs % 2 ^ k).toNat

/-- … and `uᵢ`, `yᵢ` are uncomputed. -/
@[expose] def erase (c' : ℚ) (x : Regs m K w d) : Regs m K w d :=
  (x.1, low i k x, x.2.2 + Bits.ofNat _ ((x.1 i).valMinAbs / 2 ^ k + ⌊c'⌋ + n₀ - 1).toNat)

/-- The uniform superposition of the `uᵢ ∈ [0, 2^kᵢ)`, by controlled Hadamard gates. -/
@[expose] noncomputable def superpose : Staged (Regs m K w d) (Regs m K w d) :=
  onSnd fun _ => onFst fun _ => each K fun b => hadamardIf (b < k)

/-- `(uᵢ, yᵢ)` is replaced by `zᵢ`. -/
@[expose] noncomputable def replace (c' : ℚ) : Staged (Regs m K w d) (Regs m K w d) :=
  tidy (writes (write n₀ i k c') (·.1)) ⨾ writes (erase n₀ i k c') (·.2) ⨾ clean enc

variable {N : Type} [Enc N]

/-- Step 1 for one `i`: `cᵢ`, the superposition of the `uᵢ`, `cᵢ'`, the state of `yᵢ`, the replacement by `zᵢ`; then
`cᵢ'` (from `cᵢ` and `zᵢ mod 2^kᵢ`) and `cᵢ` are uncomputed. The circuit `state cᵢ'` prepares the state of `yᵢ`; it may
act on further qubits `N`. -/
@[expose] noncomputable def procedure (state : ℚ → Staged (Bits d × N) (Bits d × N)) :
    Staged (Regs m K w d × N) (Regs m K w d × N) :=
  computing (fun x => shift μ x.1.1) (fun x => shift μ x.1.1) fun c => (onFst fun _ => superpose k) ⨾
    computing (fun x => offset k c (Bits.val x.1.2.1)) (fun x => offset k c (Bits.val (low i k x.1))) fun c' =>
      through (fun x => ((x.1.1, x.1.2.1), x.1.2.2, x.2)) (onSnd fun _ => state c') ⨾ onFst fun _ => replace n₀ i k c'

/-- The numbers `kᵢ`, `sᵢ'²`, `μ_{ji}` are computed and control this procedure; `state sᵢ'²` prepares `yᵢ`. -/
@[expose] noncomputable def coordinate (state : ℚ → ℚ → Staged (Bits d × N) (Bits d × N)) :
    Staged (Regs m K w d × N) (Regs m K w d × N) :=
  given (numbers aSq G sSq i) fun p => procedure n₀ i p.1 p.2.2 (state p.2.1)

/-- The rational numbers of Step 2 are computed, for `σ' = sᵢ'²`, and the state of `yᵢ` is prepared qubit by qubit
(Step 3). -/
@[expose] noncomputable def spread [Means] (σ' c' : ℚ) : Staged (Bits d × Spare) (Bits d × Spare) :=
  given ((List.range (2 * n₀)).map (kleinWeight ω n₀ σ' c')) fun v => qubitByQubit q d (partialSum (v.getD · 0))

end

/-! ## The circuit of Lemma A.11 -/

variable (m) (aSq ε : ℚ)

/-- `η` of Step 2. -/
@[expose] def eta : ℚ := ε / (32 * m)

/-- `n₀` of Step 2. -/
@[expose] def half : ℕ := kleinHalf aSq (8 / eta m ε ^ 2)

/-- `⌈lg (2 n₀)⌉`, the number of rotations for a coordinate. -/
@[expose] def depth : ℕ := Nat.clog 2 (2 * half m aSq ε)

/-- The error of a rotation, with the error in its angle, is at most `16 / 2^acc ≤ ε / (2 m ⌈lg (2 n₀)⌉)`. -/
@[expose] def acc : ℕ := ceilLog (32 * m * depth m aSq ε / ε)

variable [Means]

/-- The rational numbers that replace `exp (-π x)`; for `x ≤ (n₀ + 1)²` the relative error is at most `η`. -/
@[expose] noncomputable def weight (x : ℚ) : ℚ :=
  app _ (h := Means.gauss x) (ceilLog (eta m ε)⁻¹ + 5 * (half m aSq ε + 1) ^ 2)

end Klein

open Klein

/-- The number of bits for a coordinate. -/
@[expose] def kleinReg (m : ℕ) (aSq ε : ℚ) (K : ℕ) : ℕ := kleinWidth m K (half m aSq ε)

/-- A bound `K` for data of at most `β` bits. -/
@[expose] def kleinBits (β : ℕ) : ℕ := β * (β + 4)

variable [Means]

/-- The qubits of the circuit of Lemma A.11 outside the register of `z`. -/
abbrev KleinAnc (m : ℕ) (aSq ε : ℚ) (K : ℕ) : Type := (Bits K × Bits (depth m aSq ε)) × Spare

/-- The circuit of Lemma A.11, with `K` qubits for `uᵢ` and `w` qubits for each coordinate: for `i = m, m - 1, …, 1` the
superposition of the `uᵢ`, the state of `yᵢ`, the replacement by `zᵢ`. -/
@[expose] noncomputable def superposition (aSq ε : ℚ) (K w : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    Staged ((Fin m → ZMod (2 ^ w)) × KleinAnc m aSq ε K) ((Fin m → ZMod (2 ^ w)) × KleinAnc m aSq ε K) :=
  through (fun x => ((x.1, x.2.1), x.2.2)) <| rounds m fun l =>
    coordinate (half m aSq ε) aSq G sSq l.rev (spread (half m aSq ε) (acc m aSq ε) (weight m aSq ε))

end QL

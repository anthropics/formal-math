/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Klein

/-! TRUSTED; no machine here. Paper 1, Appendix E: the circuit of Lemma 34.2. The registers, `kᵢ` and `cᵢ'` are those of
Lemma A.11. -/

public section

namespace QL

open Matrix Staged ByBits

namespace Fine

variable (m : ℕ) (aSq ε : ℚ)

/-- `δ₀` -/
@[expose] def delta0 : ℚ := 1 / (8 * m)

/-- `δ₁` -/
@[expose] def delta1 : ℚ := ε ^ 2 / (2 ^ 6 * m)

/-- `𝖻² = ⌈lg (1/δ₁)⌉` -/
@[expose] def bSq : ℕ := ceilLog (delta1 m ε)⁻¹

/-- `n₀ ≥ 2`, the least integer with `(n₀ - 2)² ≥ 4 a² 𝖻²`. -/
@[expose] def half : ℕ := kleinHalf aSq (delta1 m ε)⁻¹

/-- `⌈lg (2 n₀)⌉`, the number of rotations for `yᵢ`. -/
@[expose] def depth : ℕ := Nat.clog 2 (2 * half m aSq ε)

/-- The least `t` with `3^t ≥ lg (2^4/ε²)`. -/
@[expose] def levels : ℕ := Nat.clog 3 (ceilLog (2 ^ 4 / ε ^ 2))

/-- The error of a rotation or a phase shift, with the error in its angle, is at most `16 / 2^acc ≤ ε / (8 n₁)`. -/
@[expose] def acc : ℕ := ceilLog (128 * 3 ^ levels ε * (m * (depth m aSq ε + 1) + 1) / ε)

/-- The registers of `z`, `uᵢ`, `yᵢ` and the flag qubits. -/
abbrev Regs (K w : ℕ) : Type := Klein.Regs m K w (depth m aSq ε) × Bits m

variable [Means]

/-- A rational number between `exp (-π x)` and `(1 + δ₁) exp (-π x)`, for `0 ≤ x ≤ (n₀ + 1)²`. -/
@[expose] noncomputable def weight (x : ℚ) : ℚ :=
  app _ (h := Means.gauss x) (bSq m ε + 1 + 5 * (half m aSq ε + 1) ^ 2) +
    2⁻¹ ^ (bSq m ε + 1 + 5 * (half m aSq ε + 1) ^ 2)

/-- `Vᵢ`, for `σ' = sᵢ'²`. -/
@[expose] noncomputable def bound (σ' : ℚ) : ℚ :=
  (1 + delta1 m ε) * (1 + delta0 m) * (app _ (h := Means.root σ') (bSq m ε + 1) + 2⁻¹ ^ (bSq m ε + 1))

/-- The numbers `v_y`, in the order of the set `𝓘(cᵢ')`, for `σ' = sᵢ'²`. -/
@[expose] noncomputable def weights (σ' c' : ℚ) : ℕ → ℚ := kleinWeight (weight m aSq ε) (half m aSq ε) σ' c'

/-- The list of the `v_y`, and `v̄ᵢ`. -/
@[expose] noncomputable def table (σ' c' : ℚ) : List ℚ × ℚ :=
  let v := (List.range (2 * half m aSq ε)).map (weights m aSq ε σ' c')
  (v, v.sum)

variable {m} {K w : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (i : Fin m)

/-- It prepares the state `(v̄ᵢ / Vᵢ)^(1/2) |0⟩ + (1 - v̄ᵢ / Vᵢ)^(1/2) |1⟩` of the flag qubit, for `p = v̄ᵢ / Vᵢ`. -/
@[expose] noncomputable def raise (p : ℚ) : Staged (Bits m × Spare) (Bits m × Spare) :=
  through (fun x => (Function.update x.1 i 0, x.1 i, x.2)) <| onSnd fun _ =>
    rotation (acc m aSq ε) (turnsOf (acc m aSq ε + 1) (1 - p))

/-- `Vᵢ`, the `v_y` and `v̄ᵢ` are computed; the state of `yᵢ` is prepared qubit by qubit, and then that of the flag
qubit; the numbers are uncomputed. `Vᵢ` depends on the input register, so it is a part of `𝖠` like the `v_y`. -/
@[expose] noncomputable def fill (σ' c' : ℚ) :
    Staged (Bits (depth m aSq ε) × Bits m × Spare) (Bits (depth m aSq ε) × Bits m × Spare) :=
  given (bound m ε σ') fun V => given (table m aSq ε σ' c') fun v =>
    through (fun y => ((y.1, y.2.2), y.2.1))
      (onFst fun _ => qubitByQubit (acc m aSq ε) (depth m aSq ε) (partialSum (v.1.getD · 0))) ⨾
    onSnd fun _ => raise aSq ε i (v.2 / V)

/-- Step 1 for one `i`: the procedure of Lemma A.11, with this preparation of `yᵢ`. -/
@[expose] noncomputable def coordinate : Staged (Regs m aSq ε K w × Spare) (Regs m aSq ε K w × Spare) :=
  through (fun x => (x.1.1, x.1.2, x.2)) (Klein.coordinate (half m aSq ε) aSq G sSq i (fill aSq ε i))

/-- Step 1, the circuit `𝖠`: `i = m, m - 1, …, 1`. -/
@[expose] noncomputable def flagged : Staged (Regs m aSq ε K w × Spare) (Regs m aSq ε K w × Spare) :=
  rounds m fun l => coordinate aSq ε G sSq l.rev

end Fine

open Fine

variable [Means] {A : Type}

/-- The selective phase shift `1 + (ω - 1) Π`, `ω = e^(2πi/6)`, where `Π` projects onto the basis states in `P`. -/
@[expose]
noncomputable def selective [Enc A] (q : ℕ) (P : A → Prop) [DecidablePred P] : Staged (A × Spare) (A × Spare) :=
  tidy (onSnd fun a => phaseShift q (if P a then 1 / 6 else 0))

/-- Step 3: `𝖠_0 = 𝖠`, `𝖠_(t+1) = 𝖠_t R_0 𝖠_t⁻¹ R_Π 𝖠_t`. -/
@[expose] noncomputable def amplify (base R₀ RPi : Staged A A) : ℕ → Staged A A
  | 0 => base
  | t + 1 => amplify base R₀ RPi t ⨾ RPi ⨾ (amplify base R₀ RPi t).adj ⨾ R₀ ⨾ amplify base R₀ RPi t

/-- The qubits of the circuit of Lemma 34.2 outside the register of `z`. -/
abbrev FineAnc (m : ℕ) (aSq ε : ℚ) (K : ℕ) : Type := ((Bits K × Bits (depth m aSq ε)) × Bits m) × Spare

/-- The number of bits for a coordinate. -/
@[expose] def fineReg (m : ℕ) (aSq ε : ℚ) (K : ℕ) : ℕ := kleinWidth m K (half m aSq ε)

/-- The circuit of Lemma 34.2, with `K` qubits for `uᵢ` and `w` qubits for each coordinate. `R_0` does not test the
spare qubit: it serves the approximation of rotations and phase shifts (Step 4), not the exact `𝖠`. -/
@[expose] noncomputable def fineSuperposition {m : ℕ} (aSq ε : ℚ) (K w : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    Staged ((Fin m → ZMod (2 ^ w)) × FineAnc m aSq ε K) ((Fin m → ZMod (2 ^ w)) × FineAnc m aSq ε K) :=
  through (fun x => (((x.1, x.2.1.1), x.2.1.2), x.2.2)) <| amplify (flagged aSq ε G sSq)
    (selective (acc m aSq ε) (· = 0)) (selective (acc m aSq ε) (·.2 = 0)) (levels ε)

end QL

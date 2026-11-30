/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Paper 3, Corollary 18.10 (a): the distinguisher of the basic dual attack. -/

@[expose] public section

namespace QL.P03

open QL.Common Matrix

variable {k m q p : ℕ}

/-- The number `⌈log (25 m/α)⌉` of digits. -/
def sisDigits (m : ℕ) (α : ℚ) : ℕ := Nat.clog 2 ⌈25 * m / α⌉₊

/-- `z ≠ 0`, `∑ zᵢ 𝐚ᵢ = 0` and `‖z‖ ≤ 1/(4α)`. -/
def IsDualShort (α : ℚ) (A : Matrix (Fin m) (Fin k) (ZMod q)) (z : Fin m → ℤ) : Prop :=
  z ≠ 0 ∧ Aᵀ *ᵥ (fun i => (z i : ZMod q)) = 0 ∧ 16 * α ^ 2 * (∑ i, z i ^ 2 : ℤ) ≤ 1

/-- `∑ zᵢ bᵢ` differs by less than `1/4` from an integer. -/
def NearInt (z : Fin m → ℤ) (b : Fin m → ZMod (2 ^ p)) : Prop :=
  |∑ i, z i * ((b i).val / 2 ^ p : ℚ) - round (∑ i, z i * ((b i).val / 2 ^ p : ℚ))| < 1 / 4

open _root_.Classical in
/-- The answer, if `o` is the vector that has passed the first test and the fair bit is `c`. -/
noncomputable def sisVerdict (b : Fin m → ZMod (2 ^ p)) (o : Option (Fin m → ℤ)) (c : Bool) : Bool :=
  o.elim c fun z => decide (NearInt z b)

open _root_.Classical in
/-- The law of the answer on the samples `y`. The solver `W` for SIS is run on the vectors `𝐚ᵢ`; if it returns a vector
that passes the first test, the second test gives the answer, and otherwise a fair bit does. -/
noncomputable def sisLaw (W : RandomFunction (Matrix (Fin k) (Fin m) (ZMod q)) fun _ => Fin m → ℤ) (α : ℚ)
    (y : Samples (ZMod q) (ZMod (2 ^ p)) m k) : PMF Bool :=
  (W y.1ᵀ).bind fun o => (PMF.uniformOfFintype (Fin 1 → Bool)).map fun c =>
    sisVerdict y.2 (o.filter fun z => IsDualShort α y.1 z) (c 0)

end QL.P03

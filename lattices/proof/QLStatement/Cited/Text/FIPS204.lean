/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic

/-! TRUSTED; no machine here. Rounding and hints of ML-DSA (FIPS 204, Algorithms 35 to 40). -/

public section

namespace QL.DSA

variable {q : ℕ}

/-- `m mod± α`, in `(-⌈α/2⌉, ⌊α/2⌋]`. -/
@[expose] def modPm (m : ℤ) (α : ℕ) : ℤ := if m % α ≤ α / 2 then m % α else m % α - α

/-- Power2Round (Algorithm 35). -/
@[expose] def power2Round (d : ℕ) (r : ZMod q) : ℤ × ℤ :=
  let r₀ := modPm r.val (2 ^ d)
  ((r.val - r₀) / 2 ^ d, r₀)

/-- Decompose (Algorithm 36); HighBits and LowBits (Algorithms 37, 38) are its two values. -/
@[expose] def decompose (γ₂ : ℕ) (r : ZMod q) : ℤ × ℤ :=
  let r₀ := modPm r.val (2 * γ₂)
  if r.val - r₀ = q - 1 then (0, r₀ - 1) else ((r.val - r₀) / (2 * γ₂), r₀)

/-- MakeHint (Algorithm 39). -/
@[expose] def makeHint (γ₂ : ℕ) (z r : ZMod q) : Bool := (decompose γ₂ r).1 ≠ (decompose γ₂ (r + z)).1

/-- UseHint (Algorithm 40). -/
@[expose] def useHint (γ₂ : ℕ) (h : Bool) (r : ZMod q) : ℤ :=
  let m : ℤ := (q - 1) / (2 * γ₂)
  let (r₁, r₀) := decompose γ₂ r
  if h ∧ r₀ > 0 then (r₁ + 1) % m else if h ∧ r₀ ≤ 0 then (r₁ - 1) % m else r₁

end QL.DSA

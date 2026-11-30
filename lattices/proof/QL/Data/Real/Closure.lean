/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Real.Fun
import QL.Data.Sets.Build
public import QL.Data.Real.Basic

/-! # Closure properties of the real numbers that are approximated in polynomial time -/

public section

open Real

namespace QL.PolyR

variable {Γ : Ctx} {f g : Γ.ι → ℝ} {n : Γ.ι → ℕ} {q : Γ.ι → ℚ}

/-! ### Approximations -/

theorem exists_approx (h : PolyR Γ f) : ∃ a : Γ.ι → ℕ → ℚ, PolyA Γ a ∧ ∀ i k, |a i k - f i| ≤ 2⁻¹ ^ k :=
  have ⟨_, h⟩ := h
  ⟨_, h, fun _ _ => app_spec ..⟩

/-- An approximation to a number of places that is computed. -/
theorem exists_rat (h : PolyR Γ f) (hn : PolyU Γ n) : ∃ q : Γ.ι → ℚ, Poly Γ q ∧ ∀ i, |q i - f i| ≤ 2⁻¹ ^ n i :=
  have ⟨_, h⟩ := h
  ⟨_, h.at hn, fun _ => app_spec ..⟩

local_rules [le] PolyR

/-! ### Constants and arithmetic -/

theorem ratCast (h : Poly Γ q) : PolyR Γ fun i => q i := of_app (.ratCast h)

theorem natCast (h : Poly Γ n) : PolyR Γ fun i => n i := of_app (.natCast h)

theorem zero : PolyR Γ fun _ => 0 := of_app .zero

theorem one : PolyR Γ fun _ => 1 := of_app .one

section
variable (h : PolyR Γ f)
include h

theorem sqrt : PolyR Γ fun i => √(f i) := h.elim fun _ h => of_app h.sqrt

theorem cos : PolyR Γ fun i => cos (f i) := h.elim fun _ h => of_app h.cos

theorem exp (h' : PBdR Γ f) : PolyR Γ fun i => exp (f i) := h.elim fun _ h => of_app (h.exp h'.ceil)

theorem inv_of_log (h0 : ∀ i, f i ≠ 0) (hl : PLog Γ f) : PolyR Γ fun i => (f i)⁻¹ :=
  h.elim fun _ h => of_app (h.inv h0 hl)

variable (h' : PolyR Γ g)
include h'

theorem mul : PolyR Γ fun i => f i * g i := h.elim fun _ h => h'.elim fun _ h' => of_app (h.mul h')

end

theorem ofNat {c : ℕ} [c.AtLeastTwo] : PolyR Γ fun _ => ofNat(c) := natCast (.const c)

end QL.PolyR

namespace QL

variable {Γ : Ctx} {f g : Γ.ι → ℝ}

/-! ## Positive numbers with a small relative error -/

/-- A positive number that is approximated with a small relative error. -/
structure PolyP (Γ : Ctx) (f : Γ.ι → ℝ) : Prop where
  pos : ∀ i, 0 < f i
  val : PolyR Γ f
  log : PLog Γ f

namespace PolyP

local_rules PolyP

@[poly] theorem ofNat {c : ℕ} [c.AtLeastTwo] : PolyP Γ fun _ => ofNat(c) :=
  ⟨fun _ => Nat.ofNat_pos, .ofNat, .ofNat c⟩

@[poly] theorem mul (h : PolyP Γ f) (h' : PolyP Γ g) : PolyP Γ fun i => f i * g i :=
  ⟨fun i => mul_pos (h.pos i) (h'.pos i), h.val.mul h'.val, h.log.mul h'.log⟩

@[poly] theorem inv (h : PolyP Γ f) : PolyP Γ fun i => (f i)⁻¹ :=
  ⟨fun i => inv_pos.2 (h.pos i), h.val.inv_of_log (fun i => (h.pos i).ne') h.log, h.log.inv⟩

@[poly] theorem div (h : PolyP Γ f) (h' : PolyP Γ g) : PolyP Γ fun i => f i / g i :=
  (h.mul h'.inv).congr fun _ => (div_eq_mul_inv ..).symm

@[poly] theorem sqrt (h : PolyP Γ f) : PolyP Γ fun i => √(f i) :=
  ⟨fun i => sqrt_pos.2 (h.pos i), h.val.sqrt, h.log.sqrt⟩

end PolyP

namespace PolyR

/-! With `open scoped PolyR`, `poly` follows the syntax of a real number whose parts are only known to be `PolyR`. -/

attribute [scoped poly high] ratCast natCast zero one ofNat mul
 sqrt exp
attribute [scoped poly low] PolyP.val

end PolyR

end QL

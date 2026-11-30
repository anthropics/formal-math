/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.Prints

/-! # Polynomial time on the trusted machine, from `Poly` -/

public section

namespace QL

open Machine

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {x : ∀ i, α i} {f : ∀ i, β i}

/-- One named program of the trusted machine executes `t` and computes `f`. -/
theorem Feas.exists_fp {t : ∀ i, Alg noInterface (β i)} (h : Brisk (.given x) (fun _ => ⊤) t)
    (sure : ∀ i, (t i).Sure ⊤ (· = f i)) :
    ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → FPBy s.plain C x f ∧ ∀ i, MapsBy s.plain C (x i) (t i) := by
  obtain ⟨s, c, H⟩ := h.exists_prints_given sure
  have time {C κ} (hC : (c.1 + c.2) / 6 + 1 + c.2 ≤ C) (hκ : 1 ≤ κ) : roundsAt c (64 * κ) ≤ (64 * κ) ^ C :=
    (roundsAt_le_bits c (by omega)).trans (Nat.pow_le_pow_right (by omega) hC)
  have run {C} hC i κ input (given : Gives κ input (x i)) := (H κ _ (time (C := C) hC given.begins.pos)).2 i input given
  exact ⟨s, (c.1 + c.2) / 6 + 1 + c.2, fun C hC =>
    ⟨⟨polyTime_iff.2 ⟨s.classical_plain, fun κ hκ => (H κ _ (time hC hκ)).1⟩,
    fun i κ input given => (run hC i κ input given).1⟩, fun i κ input given => (run hC i κ input given).2⟩⟩

/-- One named program of the trusted machine computes `f`. -/
theorem Poly.exists_fp (h : Poly (.given x) f) : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → FPBy s.plain C x f :=
  have ⟨s, C₀, H⟩ := h.brisk.exists_fp fun _ => .pure rfl
  ⟨s, C₀, fun C hC => (H C hC).1⟩

theorem Poly.fp (h : Poly (.given x) f) : FP x f :=
  have ⟨_, C, computes⟩ := h.exists_fp
  ⟨_, C, computes C le_rfl⟩

/-- `V` is a deterministic polynomial-time algorithm that accepts `x i` if `p i` holds, and rejects it if not. -/
structure Judges (V : Crypto.Prog Empty Empty) (C : ℕ) {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (x : ∀ i, α i)
    (p : ι → Prop) : Prop where
  time : PolyTime V C
  accepts : ∀ i, p i → Maps V C (x i) true
  rejects : ∀ i, ¬p i → Maps V C (x i) false

end QL

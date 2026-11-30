/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Probability.Basic

/-! # The uniform distribution, and maps that preserve it -/

namespace Crypto

open Function

variable {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] {K : Type} [Field K]
  [CharZero K]

@[simp] public theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n :=
  FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec n)

theorem Distribution.prod_uniform : (uniform α).prod (uniform β) = uniform (α × β) := by
  ext p; simp [Fintype.card_prod, mul_comm]

public theorem Ex_uniform_prod (f : α × β → K) :
    Ex (uniform (α × β)) f = Ex (uniform α) fun a => Ex (uniform β) fun b => f (a, b) := by
  rw [← Distribution.prod_uniform, Ex_prod]

/-- `f` of a uniform argument is uniform. -/
public structure IsUniform (f : α → β) : Prop where
  Ex_rat (h : β → ℚ) : Ex (uniform α) (fun a => h (f a)) = Ex (uniform β) h

namespace IsUniform

variable {f : α → β}

public theorem Ex_eq (H : IsUniform f) (h : β → K) : Ex (uniform α) (fun a => h (f a)) = Ex (uniform β) h := by
  classical
  have law : (uniform α).map f = uniform β := Distribution.ext fun b =>
    (Distribution.mass_map_eq_Pr ..).trans ((H.Ex_rat fun c => if c = b then 1 else 0).trans (by simp [Pr_eq_sum]))
  rw [← Ex_map, law]

public theorem of_bijective (hf : Bijective f) : IsUniform f := ⟨Ex_uniform_bijective hf⟩

public theorem comp {g : β → γ} (Hg : IsUniform g) (Hf : IsUniform f) : IsUniform fun a => g (f a) :=
  ⟨fun h => (Hf.Ex_rat fun b => h (g b)).trans (Hg.Ex_rat h)⟩

public theorem fst : IsUniform (Prod.fst : α × β → α) := ⟨fun h => by simp only [Ex_uniform_prod, Ex_const]⟩

/-- The iterated mean over the two arguments of a uniform map on pairs. -/
public theorem Ex_Ex_eq {g : α × γ → β} (H : IsUniform g) (h : β → K) :
    (Ex (uniform α) fun a => Ex (uniform γ) fun c => h (g (a, c))) = Ex (uniform β) h := by
  rw [← H.Ex_eq, Ex_uniform_prod]

end IsUniform

/-- A uniform family stays uniform when one entry is drawn afresh. -/
public theorem Ex_uniform_resample {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (h : (ι → β) → K) :
    Ex (uniform (ι → β)) h = Ex (uniform (ι → β)) fun c => Ex (uniform β) fun v => h (update c i v) :=
  have exchange : Involutive fun p : (ι → β) × β => (update p.1 i p.2, p.1 i) := fun p => by simp
  ((IsUniform.fst.comp (.of_bijective exchange.bijective)).Ex_Ex_eq h).symm

/-- The uniform mean stays below a bound that one value misses. -/
public theorem Ex_uniform_lt {f : α → ℝ} {c : ℝ} (le : ∀ a, f a ≤ c) {a : α} (lt : f a < c) : Ex (uniform α) f < c := by
  rw [Ex_uniform, div_lt_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm]
  simpa using Finset.sum_lt_sum (fun b _ => le b) ⟨a, Finset.mem_univ a, lt⟩

end Crypto

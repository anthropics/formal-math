/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.QuotientRing
public import QL.Tactic.Small

/-! # The Chinese remainder theorem for the primes that divide `q` -/

public section

namespace QL

/-- Reduction modulo a prime that divides `q`. -/
@[expose] def redPrime {q : ℕ} (p : q.primeFactors) : ZMod q →+* ZMod p :=
  ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) _

open Finset

variable {q : ℕ}

instance factPrimeFactor (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩

theorem isUnit_of_redPrime [NeZero q] (x : ZMod q) (h : ∀ p, redPrime p x ≠ 0) : IsUnit x := by
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective x
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.coprime_of_dvd fun p hp hx hq => ?_)
  have := h ⟨p, hp.mem_primeFactors hq (NeZero.ne q)⟩
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at this
  exact this hx

/-- The Chinese remainder theorem for the primes that divide `q`. -/
theorem exists_redPrime_eq (y : ∀ p : q.primeFactors, ZMod p) : ∃ x, ∀ p, redPrime p x = y p := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p => (y p).val) (fun p : q.primeFactors => p.1) univ
    (fun p _ => (Fact.out : p.1.Prime).ne_zero) fun p _ p' _ ne =>
      (Nat.coprime_primes Fact.out Fact.out).2 (Subtype.coe_ne_coe.2 ne)
  exact ⟨k, fun p => by rw [map_natCast, (ZMod.natCast_eq_natCast_iff ..).2 (hk p (mem_univ _)), ZMod.natCast_zmod_val]⟩

end QL

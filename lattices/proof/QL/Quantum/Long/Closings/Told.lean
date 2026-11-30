/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Long.Closings.Self
public import QL.Quantum.Stream.Term.Timed
public import QL.Quantum.Long.Guest
public import QL.Quantum.Texts.Jobs.Closing

/-! # Programs for long circuits that compute their level from the numbers they are told -/

public section

namespace QL

open Crypto Machine Long

/-- The program that computes its level `L` and follows its code for `roundsAt a L` rounds, with long circuits. -/
@[expose] def Machine.Source.long (s : Machine.Source) : Prog Empty Empty :=
  silence (Long.noting.parCode (hosted s.code) s.a s.level).assemble

/-- A level with rounds packs four numbers. -/
private theorem exists_packs {Λ : ℕ} (pos : 0 < mid.eval Λ) :
    ∃ a b j L, Packs a b j L ∧ Λ = packed a b j L := by
  have split (x : ℕ) : x = 0 ∨ ∃ i r, x = 2 ^ i + r ∧ r < 2 ^ i := (eq_or_ne x 0).imp_right fun ne =>
    have := Nat.log2_self_le ne
    have := Nat.lt_log2_self (n := x)
    ⟨x.log2, x - 2 ^ x.log2, by omega, by omega⟩
  have rest_le (e : LenExpr) : (rest e).eval Λ ≤ e.eval Λ := Nat.sub_le ..
  obtain rfl | ⟨a, x, rfl, first⟩ := split Λ
  · exact absurd pos (by decide)
  have one := (eval_lead_rest (e := .var) (n := 2 ^ a + x) rfl first).2
  obtain rfl | ⟨b, y, rfl, second⟩ := split x
  · exact absurd (pos.trans_le ((rest_le _).trans one.le)) (lt_irrefl 0)
  have two := (eval_lead_rest one second).2
  obtain rfl | ⟨j, L, rfl, third⟩ := split y
  · exact absurd (pos.trans_eq two) (lt_irrefl 0)
  have lt {i k r : ℕ} (h : 2 ^ i + r < 2 ^ k) : i < k := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega)
  exact ⟨a, b, j, L, ⟨third, lt second, lt first⟩, rfl⟩

/-- Told `ps`, on `input`, the program carries out and executes `t` within `N` steps and on `N` qubits, and writes `L`
words; its level is `Λ`. -/
structure Long.Leads (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (L N : ℕ) (t : Alg runSig (List Bool))
    (Λ : ℕ) : Prop where
  carries : ∃ E : ℕ, t.events runAll ≤ E ∧ Carries P ps input L E N N t
  enacted : Enacted P ps input L t {Λ}

/-- One code follows the algorithms `t i`; every program that computes the level `L i` carries them out. -/
theorem Timed.exists_told {ι : Type} {L : ι → ℕ} {input : ι → List Word} {t : ι → Alg runSig (List Bool)}
    (h : Long.Prompt (top L input) t) : ∃ᵈ (c : BinaryTree) (a : ℕ × ℕ), ∀ {l e ps x s N}, Informed ps (l + x + 2) →
      e.eval (Par.params ps) = l → e.Below (Par.params ps) (l + x + 2) → e.size ≤ s →
      timeCoef (textSize (hosted c)) a s x * timeAt a l ≤ N →
      ∃ Λ, ∀ i, L i = l → Leads (Machine.Source.long ⟨c, a, e⟩) ps (input i) l N (t i) Λ := by
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, fits⟩ := h.fits_all
  obtain ⟨c, a, follows⟩ := h.feas.exists_follows (hE.max hB)
  refine ⟨c, a, fun {l e ps x s N} hps value below size time => ?_⟩
  obtain ⟨Λ, level, rounds, small, makes⟩ := Long.noting.makes_par (c₀ := hosted c) (a := a) hps value below size time
  refine ⟨Λ, ?_⟩
  rintro i rfl
  obtain ⟨⟨K, sim, enough⟩, -⟩ := follows i
  obtain ⟨a', b, j, L', packs, rfl⟩ := exists_packs (Λ := Λ) (by omega)
  obtain ⟨-, -, mid, low⟩ := packs.eval
  obtain rfl : L' = L i := low.symm.trans level
  replace makes := makes (input i) N small
  have bound : B i ≤ 2 ^ j := by
    have : max (E i) (B i) ≤ (K + 1) * max (E i) (B i) := Nat.le_mul_of_pos_left _ K.succ_pos
    omega
  have cells := packs.two_mul_mid
  have acts := packs.two_mul_width
  have follows : Follows runLaws.ans c (input i) (L i) (max (E i) (B i)) (2 ^ j) (t i) := ⟨K, sim, by omega⟩
  have asks := (fits i).mono fun _ fit => fit.mono bound (show _ ≤ 2 ^ a' by omega) (show _ ≤ 2 ^ b by omega)
  have few : (t i).events runAll ≤ (max (E i) (B i) : ℕ) := (events i).trans (Nat.cast_le.2 (le_max_left ..))
  exact ⟨⟨_, few, carries_of_makes makes packs (by omega) follows asks (Nat.le_add_left ..)⟩,
    (enacts_of_makes makes packs (by omega) follows asks (Nat.le_add_left ..)
      (Set.mem_singleton _)).enacted few⟩

end QL

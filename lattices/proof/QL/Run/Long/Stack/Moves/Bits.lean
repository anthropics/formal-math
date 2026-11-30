/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.Moves.Words

/-! # Moves: a list of bits that is given by its word -/

public section

namespace QL.Errand

open QL.BinaryTree Tape

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {L L' : Γ.ι → St} {N : Γ.ι → ℕ} {b : ∀ i, β i}
  {l : Γ.ι → List Bool} {v : Γ.ι → BinaryTree} {r : Γ.ι → List Sym}

/-- An automaton reads the word of a list of bits: its next state, and the bit that it has found. -/
private def unpackStep (q : ℕ) (x : Bool) : ℕ × List Bool :=
  if q = 0 then (x.toNat, []) else if q = 1 then (2 * x.toNat, [x]) else ((q + 1) % 4, [])

/-- The state and the bits found after the symbols `u`. -/
private def unpacked (u : List Bool) (s : ℕ × List Bool := (0, [])) : ℕ × List Bool :=
  u.foldl (fun s x => ((unpackStep s.1 x).1, s.2 ++ (unpackStep s.1 x).2)) s

private theorem unpacked_prefixCode (w o : List Bool) : unpacked (enc w).prefixCode (0, o) = (0, o ++ w) := by
  induction w generalizing o with
  | nil => simp [unpacked, unpackStep, prefixCode]
  | cons x w ih =>
    have rest := ih (o ++ [x])
    cases x <;> simpa [unpacked, unpackStep, prefixCode] using rest

private theorem unpacked_le (u : List Bool) : (unpacked u).1 ≤ 3 := by
  induction u using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton u x _ =>
    have := x.toNat_le
    simp only [unpacked, List.foldl_concat, unpackStep]
    split_ifs <;> dsimp only <;> omega

/-- The word of the list `l` fills the stack `j`; the bits of `l` are laid on the stack `d`. -/
theorem unpackBits (j d : ℕ) (l : Γ.ι → List Bool) (e : ∀ i, L i j = cur (enc (l i)))
    (hN : Fit Γ (fun i => N i) fun i => leafCount (l i)) (apart : Distinct [j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j []).put d (laid (l i))) N fun _ => () := by
  have ne : j ≠ d := by simpa using apart.1
  let ρ i (u : List Bool) := ((L i).set j []).put d (laid (unpacked u).2)
  refine taken (r := fun _ => []) (fun i => (e i).trans (List.append_nil _).symm) (starts (ends (of_enc
    (drain j (l := fun i => (enc (l i)).prefixCode) (x := fun _ u => (unpacked u).1) (ρ := ρ) (apart.2 j (by simp))
      hN.prefixCode (.const 0) (.of_le (.const 8) ?_) ?_) fun _ => by rw [unpacked_prefixCode]; rfl)
    fun _ => by simp [ρ, unpacked_prefixCode]) fun _ => by simp [ρ, cur, unpacked])
  · rintro i _ ⟨u, -, rfl⟩
    exact (leafCount_nat_le_of_le (k := 2) ((unpacked_le u).trans (by decide))).trans (by decide)
  · have step : Poly (Γ.ext (fun _ => Hid (List Bool × List Sym) × ℕ × Bool) fun i y =>
        y.1.val.1 ++ [y.2.2] <+: (enc (l i)).prefixCode ∧ y.2.1 = (unpacked y.1.val.1).1)
        fun p => unpackStep p.2.1.2.1 p.2.1.2.2 := by poly [unpackStep]
    refine seq (pushAll d (step.snd.list_map (f := fun _ => some) (.some .var)) (apart.2 d (by simp)))
      (finish step.fst ?_ ?_)
    all_goals
      rintro ⟨i, ⟨⟨u, r⟩, q, x⟩, known⟩
      obtain rfl : q = (unpacked u).1 := known.2
    · simp [unpacked]
    · simp [ρ, St.put_comm ne.symm, unpacked, laid]

end QL.Errand

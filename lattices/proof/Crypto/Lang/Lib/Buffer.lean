/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Lib.Vec

/-! # A vector of words as a buffer that is filled from its start -/

namespace Crypto.Lang.Buffer

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- Append a word, if it fits. -/
@[expose] public proc push {B : ℕ} (size B) (in x : word) (var out : vec B) (var top : idx (B + 1)) :=
  if let j : idx B := top then
    out[j] := x
    top := j + 1

/-- Append a number in unary, then a zero. -/
@[expose] public proc pushUnary {B m : ℕ} (size B) (in v : idx m) (var out : vec B) (var top : idx (B + 1)) :=
  for i in range B until v ≤ i do push 1 out top
  push 0 out top

variable {B m : ℕ} (μ : Fin B → Word) (l : List Word)

/-- A buffer that held `μ` after the words `l` were appended. -/
@[expose] public def cells : Fin B → Word := fun i => l.getD i (μ i)

/-- Its first free position. -/
@[expose] public def height (B : ℕ) (l : List Word) : Fin (B + 1) := ⟨min l.length B, by omega⟩

variable {l}

/-- With room for it, the word is appended. -/
public theorem den_push (room : l.length < B) (u : Unit) (x : Word) :
    ⟦push (Θ := Θ)⟧ (u, x, ()) { out := cells μ l, top := height B l } =
      .done { out := cells μ (l ++ [x]), top := height B (l ++ [x]) } := by
  run_proc [push, height, Nat.min_eq_left room.le, room, List.length_append, List.length_singleton,
    Nat.min_eq_left room, dite_true]
  congr 2
  funext i
  rw [Function.update_apply]
  grind [cells]

/-- With room for them, the ones and the zero are appended. -/
public theorem den_pushUnary (u : Unit) (v : Fin m) (room : l.length + v < B) :
    ⟦pushUnary (Θ := Θ)⟧ (u, v, ()) { out := cells μ l, top := height B l } =
      .done { out := cells μ (l ++ (.replicate v 1 ++ [0])), top := height B (l ++ (.replicate v 1 ++ [0])) } := by
  let ones (i : ℕ) := l ++ List.replicate (min i v) 1
  run_proc [pushUnary]
  rw [forUntil_eq_forM fun _ _ _ => by omega,
    forM_eq (fun i => (cells μ (ones i), height B (ones i), ())) (by simp [ones]) (fun i => ?_) rfl]
  · run_proc [ones, Nat.min_eq_right (show v ≤ B by omega), den_push μ (l := l ++ .replicate v 1) (by simpa),
      List.append_assoc]
  run_proc [den_push μ (l := ones i) (by simp [ones]; omega)]
  split
  · next h => simp [ones, Nat.min_eq_left h.le, Nat.min_eq_left (Nat.succ_le_of_lt h), List.replicate_succ']
  · next h => simp [ones, Nat.min_eq_right (Nat.not_lt.1 h), Nat.min_eq_right (Nat.le_succ_of_le (Nat.not_lt.1 h))]

end Crypto.Lang.Buffer

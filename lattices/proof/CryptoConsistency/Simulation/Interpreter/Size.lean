/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Flat.Space
public import CryptoConsistency.Simulation.Interpreter.State

/-! # A state within a space has a bounded size (`sizeLe_encode`)

The interpreter keeps one entry for each cell other than zero. The space of the run and the length of the input bound
the number of these cells and the length of every natural of the flat state. -/

namespace Crypto.Complexity.Interpreter

open Commands Flat

/-- The size of the states within space `S`: 64 bits for each word, and room for a word and for small multiples. -/
@[expose] public def stateSize (n B S : ℕ) : ℕ := 64 * S + n + B + 66

/-- The state for a flat state within a space has the size `stateSize`. -/
public theorem sizeLe_encode {X : Type} {n B S : ℕ} {s : Flat.State} (h : s.WithinSpace n B S) (v : Flags X) :
    SizeLe (stateSize n B S) (encode v s) := by
  generalize hZ : stateSize n B S = Z
  rw [stateSize] at hZ
  have pow {a} (ha : a ≤ Z) : 2 ^ a ≤ 2 ^ Z := Nat.pow_le_pow_right two_pos ha
  have few : Z < 2 ^ Z := Nat.lt_two_pow_self
  have short : 64 * 2 ^ (64 * S) ≤ 2 ^ Z := (pow_add 2 6 _).ge.trans (pow (by omega))
  have bits : 2 ^ (64 * S) - 1 < 2 ^ Z := by omega
  have word (w : Word) : w.toNat < 2 ^ Z := w.isLt.trans_le (pow (by simp only [wordBits]; omega))
  have named {f : ℕ → ℕ} (off : ∀ j, B ≤ j → f j = 0) (le : ∀ j, f j < 2 ^ Z) : TabSizeLe Z f :=
    ⟨.range B, by simp; omega, fun j hj => have := mt (off j) hj; ⟨by simpa using this, by omega, le j⟩⟩
  have window {w : Window} (e : w.Le S) : TabSizeLe Z (winTab w) :=
    ⟨.range S, by simp; omega, fun j hj => by have := e.w; have := e.pos j; grind [winTab]⟩
  refine ⟨fun r => ?_, fun t => ?_, fun _ => Z.zero_le, Z.zero_le, Z.zero_le⟩
  · have := h.width; have := h.win.w
    cases r <;> simp only [numbers]
    case buf ν => have := (h.link ν).buf; omega
    case hostW ν => have := (h.link ν).host.w; omega
    case result d => have := (h.frame d).dst; omega
    case bits d => have := (h.frame d).bits; simp only [words, wordBits] at this; omega
    case qubits d => have := (h.frame d).qubits; omega
    case callerW d => have := (h.frame d).caller.w; omega
    all_goals omega
  · cases t with
    | mem u =>
      obtain ⟨keys, card, mem⟩ := h.cells u
      have half : 2 * n < 2 ^ Z := (Nat.mul_lt_mul_left two_pos).2 Nat.lt_two_pow_self |>.trans_le
        ((pow_succ' ..).ge.trans (pow (by omega)))
      exact ⟨keys, by omega, fun a ha =>
        have := mem a fun e => ha (congrArg BitVec.toNat e); ⟨this.1, by omega, word _⟩⟩
    | areg u => exact named (h.regs u).areg fun j => (h.aregs u j).trans_lt bits
    | dreg u => exact named (fun d hd => congrArg BitVec.toNat ((h.regs u).dreg d hd)) fun _ => word _
    | saved ν => exact named (h.saved ν) fun j => ((h.link ν).regs j).trans_lt bits
    | host ν => exact window (h.link ν).host
    | caller d => exact window (h.frame d).caller
    | win => exact window h.win
    | new => exact ⟨∅, by simp [tables]⟩

end Crypto.Complexity.Interpreter

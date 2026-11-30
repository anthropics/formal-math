/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Told.Handing
public import QL.Host.Told.Prefaced
public import QL.Close.Short.ToPoly

/-! # A function in polynomial time, and then any given quantum program on the words of the value -/

public section

namespace QL

open Tape Crypto Common Machine

variable {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] {x : ∀ i, α i} {f : ∀ i, γ i}

/-- Closing: given `x i` in any number of words, one program computes `f i` and runs the given program `B` on the `L`
words of `f i`. -/
theorem Poly.exists_handed (hf : Poly (.given x) f) (B : Prog Empty Empty) :
    ∃ (P : Prog Empty Empty) (C : ℕ), ∀ i κ input, Gives κ input (x i) →
      let L := (QL.wordsOf (f i)).length
      64 * L ≤ (64 * κ) ^ C ∧ ∀ (N s : ℝ) (m : ℕ) (Φ : ((BitVec m → Prop) → ℝ) → Prop),
        Within B [L] (QL.wordsOf (f i)) N s Φ → Within P [κ] input (N + (64 * κ : ℕ) ^ C) s Φ := by
  let J := {p : ι × List Crypto.Word // Gives p.2.length p.2 (x p.1)}
  let sz (p : J) := p.1.2.length
  have given : Poly (fed sz (fun _ => 0) (·.1.2)) fun p => x p.1.1.1 :=
    poly_fed.fst.of_prefix fun p => inputBits_length p.1.1.2 ▸ p.1.2.begins
  have value := hf.le given.le_given
  obtain ⟨s, _, time, passes⟩ := Poly.exists_handing (sz := sz) (input := (·.1.2))
    (v := fun p => (enc (f p.1.1)).prefixCode) value.enc.val_prefixCode .sz
  obtain ⟨_, words, short⟩ := value.un_wordBits.bd.of_ext (small_fed .sz (.const 0))
  obtain ⟨c, hc⟩ := time.exists_le_bits
  obtain ⟨d, hd⟩ := words.exists_le_bits
  refine ⟨(s.handing .nil).before B, c + d, fun i κ input given => ?_⟩
  obtain rfl := given.1
  have pos := given.begins.pos
  have power {e} (le : e ≤ c + d) : (64 * input.length) ^ e ≤ (64 * input.length) ^ (c + d) :=
    Nat.pow_le_pow_right (by omega) le
  exact ⟨(short ⟨(i, input), given⟩ _ rfl).trans ((hd _ pos).trans (power le_add_self)), fun N s m Φ run =>
    ((wordsOf_eq (f i) ▸ passes ⟨(i, input), given⟩).within run).mono
      (add_le_add_right (by exact_mod_cast (hc ⟨(i, input), given⟩ pos).trans (power le_self_add)) N) le_rfl
      fun _ => id⟩

end QL

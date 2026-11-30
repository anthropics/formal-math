/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Interpreter.Instructions
import Crypto.Words.Memory

/-! # Blocks of entries and of bits, long numbers, windows

Each loop names its state after `i` turns. On the way a table is no larger than the first and the last together, so
a loop adds to the size no more than a bound `Z` on what it leaves. -/

namespace Crypto.Complexity.Interpreter

open Commands Cmd Flat
open Function (update update_apply)

variable {X : Type} {Z n p : ℕ} {a : State X} {t t' : Tab} {f g : ℕ → ℕ}

/-! ## Blocks of entries -/

/-- A table that agrees at each key with a table of size `z` or one of size `Z`. -/
theorem tabSizeLe_of_either {z : ℕ} {f₁ f₂ : ℕ → ℕ} (h₁ : TabSizeLe z f₁) (h₂ : TabSizeLe Z f₂)
    (either : ∀ i, f i = f₁ i ∨ f i = f₂ i) : TabSizeLe (z + Z) f := by
  obtain ⟨keys₁, card₁, h₁⟩ := h₁
  obtain ⟨keys₂, card₂, h₂⟩ := h₂
  have := Nat.pow_le_pow_right Nat.two_pos (z.le_add_right Z)
  have := Nat.pow_le_pow_right Nat.two_pos (Z.le_add_left z)
  refine ⟨keys₁ ∪ keys₂, (Finset.card_union_le ..).trans (by omega), fun i hi => ?_⟩
  have := h₁ i; have := h₂ i; have := either i
  grind

/-- The state after `i` turns of `fill`, the value for the place `j` being `g j`. -/
@[expose] public def filled (g : ℕ → ℕ) (t : Tab) (a : State X) (i : ℕ) : State X := { a with
  v := { a.v with flag := decide (i = a.num .cnt) }
  num := fun r => match r with
    | .src | .dst => a.num r + i
    | .cnt => a.num r - i
    | .lit => 0
    | .val => if i = 0 then a.num r else g (a.num .src + (i - 1))
    | r => a.num r
  tab := update a.tab t (writeAt (a.tab t) (a.num .dst) ((List.range i).map fun j => g (a.num .src + j))) }

/-- The block is written; it is part of a table `last` of size `Z`. -/
theorem grows_fill {get : NumOp Reg Tab (Flags X)} {last : ℕ → ℕ} (small : TabSizeLe Z last)
    (part : ∀ j < a.num .cnt, last (a.num .dst + j) = g (a.num .src + j))
    (hget : ∀ i, get.step (filled g t a i) =
      { filled g t a i with num := update (filled g t a i).num .val (g (a.num .src + i)) }) :
    Grows numSize (Z + 1) (fill get t) a (filled g t a (a.num .cnt)) (a.num .cnt) := by
  refine grows_times _ (by simp [loopFree]) ?_ (fun _ _ => rfl) (fun i hi => ?_) fun z h i hi => ?_
  · simp [filled, eq_comm]
    funext r; cases r <;> simp
  · simp only [eval, hget]
    simp [filled, List.range_succ, ← writeAt_append, writeAt_single_eq_update]
    exact ⟨by omega, funext fun r => by cases r <;> simp [Nat.add_assoc, Nat.sub_sub]⟩
  · have up := h.mono (show z ≤ z + (Z + 1) by omega)
    have tab : TabSizeLe (z + Z) ((filled g t a i).tab t) := tabSizeLe_of_either (h.tab t) small fun j => by
      have := part (j - a.num .dst)
      simp only [filled, Function.update_self, writeAt_range]; grind
    refine { up with num := fun r => ?_, tab := fun t₁ => ?_ }
    · have twice : 2 * 2 ^ z ≤ 2 ^ (z + (Z + 1)) :=
        (pow_succ' ..).ge.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have := h.num r; have := h.num .cnt
      cases r <;> simp only [filled] <;> try omega
      split
      · omega
      · exact part (i - 1) (by omega) ▸ (small.mono (Z' := z + (Z + 1)) (by omega)).lt _
    · by_cases e : t₁ = t
      exacts [e ▸ tab.mono (Nat.le_succ _), by simpa [filled, e] using up.tab t₁]

/-- The block is copied from another table; it is part of a table `last` of size `Z`. -/
public theorem grows_copyWords (ne : t ≠ t') {last : ℕ → ℕ} (small : TabSizeLe Z last)
    (part : ∀ j < a.num .cnt, last (a.num .dst + j) = a.tab t (a.num .src + j)) :
    Grows numSize (Z + 1) (copyWords t t') a (filled (a.tab t) t' a (a.num .cnt)) (a.num .cnt) :=
  grows_fill small part fun _ => by simp [filled, ne]

/-! ## Blocks of bits -/

/-- Bits copied between memories are whole entries and the low bits of one more. -/
theorem wordTab_readBits (M M' : ℕ → Word) (v : ℕ) : wordTab (writeAt M' p (toWords (readBits M v n))) =
    let whole := writeAt (wordTab M') p ((List.range (n / 64)).map fun j => wordTab M (v + j))
    if n % 64 = 0 then whole else update whole (p + n / 64) (wordTab M (v + n / 64) % 2 ^ (n % 64)) := by
  have word j (hj : j < (toWords (readBits M v n)).length) : (toWords (readBits M v n))[j].toNat =
      if j < n / 64 then wordTab M (v + j) else wordTab M (v + j) % 2 ^ (n % 64) := by
    have : j < (n + 63) / 64 := by simpa [words] using hj
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [getElem_toWords, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', apply_ite (Nat.testBit · i),
      Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
    by_cases hi : i < 64
    · by_cases h : 64 * j + i < n
      · rw [getLsbD_readBits _ _ _ _ h, show (64 * j + i) / wordBits = j by grind,
          show (64 * j + i) % wordBits = i by grind]
        grind
      · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; grind
    · simp [hi, BitVec.getLsbD_of_ge (M (v + j)) i (by simpa using hi)]
  funext i
  have : (toWords (readBits M v n)).length = (n + 63) / 64 := by simp [words]
  simp only [wordTab, writeAt_apply] at word ⊢
  grind [writeAt_range]

/-- `m` bits copied from address `v` of one memory to address `p` of another. -/
public theorem grows_copyBits (ne : t ≠ t') (M M' : ℕ → Word) (v p m : ℕ)
    (ready : a.tab t = wordTab M ∧ a.tab t' = wordTab M' ∧ a.num .src = v ∧ a.num .dst = p ∧ a.num .cnt = m)
    (small : TabSizeLe Z (wordTab (writeAt M' p (toWords (readBits M v m))))) :
    Grows numSize (Z + 1) (copyBits t t') a (tidy.eval nums
      { a with tab := update a.tab t' (wordTab (writeAt M' p (toWords (readBits M v m)))) }) (m / 64) := by
  obtain ⟨ht, ht', rfl, rfl, rfl⟩ := ready
  rw [wordTab_readBits] at small ⊢
  have low : a.num .cnt % 64 % 2 ^ 64 = a.num .cnt % 64 := by omega
  refine .as (.line (by simp) <| .line rfl <| .andLine (grows_copyWords ne small fun i hi => ?_)
    (by simp [loopFree])) le_rfl (by simp [eval]) ?_
  · simp [eval, ht] at hi ⊢; grind [writeAt_range]
  · have mask (w : Word) : w.toNat % 2 ^ (a.num .cnt % 64) % 2 ^ 64 = w.toNat % 2 ^ (a.num .cnt % 64) :=
      Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt w.isLt)
    simp only [Nat.reducePow] at mask
    simp only [eval, eval_tidy]
    by_cases h : a.num .cnt % 64 = 0 <;>
      simp [filled, ht, ht', h, ne, BitVec.toNat_eq, low, wordTab, mask, scratchRegs] <;>
      funext r <;> cases r <;> simp [cleared, scratchRegs]

/-! ## Long numbers -/

/-- The state after the `i` highest of the words `ws`, which end at `src`, have been read. -/
@[expose] public def loaded (ws : List Word) (a : State X) (i : ℕ) : State X := { a with
  v := { a.v with flag := decide (i = ws.length) }
  num := fun r => match r with
    | .src | .cnt => a.num r - i
    | .lit => 0
    | .val => if i = 0 then a.num r else (ws.getD (ws.length - i) 0).toNat
    | .a => wordsNum (ws.drop (ws.length - i))
    | r => a.num r }

/-- The `n` words at `v` are read as one number, of at most `Z` bits. -/
public theorem grows_loadWords {M : ℕ → Word} {v : ℕ}
    (ready : a.tab t = wordTab M ∧ a.num .src = v + n ∧ a.num .cnt = n ∧ a.num .a = 0)
    (small : wordsNum (readWords M v n) < 2 ^ Z) :
    Grows numSize Z (loadWords t) a (loaded (readWords M v n) a n) n := by
  obtain ⟨ht, src, cnt, zero⟩ := ready
  have word i (hi : i < n) : (readWords M v n).getD i 0 = M (v + i) := by simp [readWords, hi]
  refine grows_times _ (by simp [loopFree]) ?_ (fun _ _ => by simp [loaded]) (fun i hi => ?_) fun z h i hi =>
    { h.mono (z.le_add_right Z) with num := fun r => ?_ }
  · simp [loaded, cnt, eq_comm]
    funext r; cases r <;> simp [zero, List.drop_of_length_le, wordsNum]
  · have next : (readWords M v n).drop (n - (i + 1)) = M (v + (n - (i + 1))) :: (readWords M v n).drop (n - i) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), show n - (i + 1) + 1 = n - i by omega]; simp [readWords]
    simp only [loaded, length_readWords, next, word _ (show n - (i + 1) < n by omega)]
    simp [eval, ht, src, cnt, show v + n - i - 1 = v + (n - (i + 1)) by omega]
    refine ⟨by omega, funext fun r => ?_⟩
    cases r <;> simp [src, cnt, wordsNum, wordBits, Nat.sub_sub, Nat.add_comm]
    omega
  · have := Nat.pow_le_pow_right Nat.two_pos (z.le_add_right Z)
    have := Nat.pow_le_pow_right Nat.two_pos (Z.le_add_left z)
    have ⟨_, _, val⟩ := h.tab t
    have := h.num r; have := wordsNum_drop_le (readWords M v n) (n - i)
    have := val (v + (n - i)); have := word (n - i)
    grind [loaded, length_readWords]

/-! ## Windows -/

/-- The fresh positions become the window. -/
public theorem grows_openWin (small : TabSizeLe Z (winTab ⟨(a.num .bank + ·), a.num .width⟩)) :
    Grows numSize (Z + 1) openWin a (tidy.eval nums { a with
      num := update a.num .bank (a.num .bank + a.num .width)
      tab := update a.tab .win (winTab ⟨(a.num .bank + ·), a.num .width⟩) }) (a.num .width) := by
  refine .as (.line rfl <| .andLine (grows_fill (g := id) small (by simp +contextual [eval, winTab]) fun _ => rfl)
    (by simp [loopFree])) le_rfl (by simp [eval]) ?_
  simp [eval, eval_tidy, filled, scratchRegs, funext_iff, update_apply, cleared]
  exact ⟨fun r => by cases r <;> simp, by grind [writeAt_range, winTab]⟩

/-- The block and the host's window become the window `w`. -/
public theorem grows_lend {ν : ℕ} (dst : a.num .dst = 0) (new : a.tab .new = fun _ => 0) {w : ℕ → ℕ}
    (hw : ∀ i, w i = if i < a.num .cnt then a.tab .win (a.num .src + i)
      else if i < a.num .cnt + a.num (.hostW ν) then a.tab (.host ν) (i - a.num .cnt) else 0) (small : TabSizeLe Z w) :
    Grows numSize (2 * (Z + 1)) (lend ν) a (tidy.eval nums { a with
        num := update a.num .width (a.num .cnt + a.num (.hostW ν)), tab := update a.tab .win w })
      (a.num .cnt + a.num (.hostW ν)) := by
  refine .as (.seq (grows_copyWords (by simp) small ?_) <| .line rfl <|
    .andLine (grows_copyWords (by simp) small ?_) (by simp [loopFree])) (by omega) (by simp [eval, filled]) ?_
  · simp +contextual [hw, dst]
  · simp +contextual [eval, filled, hw, dst]
  · obtain rfl : writeAt (writeAt (fun _ => 0) 0 ((List.range (a.num .cnt)).map fun j => a.tab .win (a.num .src + j)))
        (a.num .cnt) ((List.range (a.num (.hostW ν))).map (a.tab (.host ν))) = w := by
      funext i; simp only [writeAt_range, hw]; grind
    simp [eval, eval_tidy, filled, dst, new]
    funext r; cases r <;> simp [cleared, scratchRegs]

end Crypto.Complexity.Interpreter

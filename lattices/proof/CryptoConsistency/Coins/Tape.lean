/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Deciding
import CryptoConsistency.Coins.Split
import CryptoConsistency.Deterministic.Clock
import CryptoConsistency.Hosting.Feed
import Crypto.Comp.Cases
import Crypto.Probability.Bits
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
import Mathlib.Data.List.GetD

/-! # A random string replaces the coin

A classical program with the coin is a program without it on the input followed by a random string, from which a host
reads the coins as from a tape. The clock turns it into a language in P. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Lang Quantum
open Asm Asm.Code Hosting
open scoped PolyBd

namespace Coins

variable {α : Type} {T : ℕ}

/-! ## Success, tape by tape -/

/-- The coin answered by the next word of the tape, while there is one. -/
abbrev onTape : Handler coinArity.qsig noOracle (List Word) where
  call | none, _, w :: τ => .done (w, τ) | none, _, [] => abort
  qcall := nofun

/-- The value of `f` at the result on the tape `τ`, if there is one. -/
noncomputable def valueOn (t : Comp coinArity.qsig α) (f : α → ℝ) (τ : List Word) : ℝ :=
  match simulate onTape 0 t τ with
  | .done y => f y.1
  | _ => 0

/-- The mean over the coins is the mean over the tapes. -/
theorem mean_eq_Ex {t : Comp coinArity.qsig α} (cl : t.Classical) (f : α → ℝ) : ∀ T, t.CallsWithin (fun _ => 1) T →
    mean t f = Ex (uniform (Fin T → Word)) fun τ => valueOn t f (.ofFn τ) := by
  refine cl.induction (fun a _ _ => by simp [valueOn]) ?_ fun _ _ => (Ex_const _ 0).symm
  rintro (_ | ⟨⟨⟩⟩) q k ih (_ | T) ⟨left, calls⟩
  · cases left
  rw [mean_coin, ← (IsUniform.of_bijective (Fin.consEquiv fun _ => Word).bijective).Ex_Ex_eq]
  exact Ex_congr _ fun w => (ih w T (calls w)).trans (Ex_congr _ fun τ => by rw [List.ofFn_succ]; rfl)

/-- After the input, the words of an input followed by a random string are random. -/
theorem isUniform_words (x : List Bool) {g N : ℕ} (after : words x.length ≤ g) (long : 64 * (g + T) ≤ N) :
    IsUniform fun (r : Fin N → Bool) (j : Fin T) => memOf (inputWords (x ++ .ofFn r)) (g + j) := by
  have := le_words_mul x.length
  let place (p : Fin T × Fin 64) : Fin N := ⟨64 * (g + p.1) + p.2 - x.length, by omega⟩
  have distinct : Function.Injective place := fun p q e => by
    have := congrArg Fin.val e
    exact Prod.ext (Fin.ext (by dsimp only [place] at this; omega)) (Fin.ext (by dsimp only [place] at this; omega))
  convert IsUniform.ofBits distinct using 3 with r j
  refine BitVec.eq_of_getLsbD_eq fun i (hi : i < 64) => ?_
  rw [getLsbD_input_add _ _ hi, List.getD_append_right _ _ _ _ (by omega)]
  simp [hi, place, show 64 * (g + j) + i - x.length < N by omega]

/-! ## The host that reads the tape -/

/-- The answer to a coin: the next word of the tape, written where answers are found. A coin has no query, so the
register for its address serves as the head. -/
abbrev nextWord : Code Empty Empty :=
  atom (.aadd Reg.query (.lit 1)) ;; atom (.ld 0 (.reg Reg.query)) ;; atom (.st (.reg Reg.answer) (.reg 0))

/-- The head has not moved back, and the tape `τ` lies after it. -/
structure AtCoin (n : ℕ) (τ : List Word) (D : Store) : Prop extends Lengths.Ending {} n D where
  answer : D.aregs Reg.answer = words n + words 1
  head : words n + words 1 ≤ D.aregs Reg.query
  tape : ∀ j : Fin τ.length, D.mem (D.aregs Reg.query + 1 + j) = τ[j.1]

theorem serves_nextWord {n buf q τ D} (h : AtCoin n τ D) :
    Serves noOracle 0 ⊤ onTape buf none q τ D (fun τ E j => AtCoin n τ E ∧ j ≤ 4) (.code nextWord) := by
  obtain _ | ⟨w, τ⟩ := τ
  · exact .never rfl
  refine .code (fun _ _ => trivial) ?_
  rw [show D.write _ (toWords q) = D from congrArg ({ D with mem := · }) (writeAt_nil ..)]
  have next : D.mem (D.aregs Reg.query + 1) = w := h.tape 0
  have low : D.aregs Reg.answer ≤ D.aregs Reg.query := h.answer.trans_le h.head
  refine .atom_seq trivial <| .atom_seq trivial <| .atom trivial ⟨?_, ?_, le_rfl⟩
  · simp [Store.result, readBits, readWords, wordsBits, wordsNum, words, wordBits, writeAt, ← next]
  · exact
      { result := h.result, bits := h.bits, answer := h.answer, head := h.head.trans (Nat.le_add_right _ 1)
        tape j := (writeAt_outside _ _ _ (.inr (show D.aregs Reg.answer + 1 ≤ D.aregs _ + 1 + 1 + j by omega))).trans
          ((congrArg D.mem (show D.aregs _ + 1 + 1 + j = _ + 1 + (j + 1) by omega)).trans (h.tape j.succ)) }

/-- After the prologue `c`, run `G` with the coins that follow the cells for the result and for the answer. -/
abbrev readingTape (c : Code Empty Empty) (G : Prog (Adjoin Empty) Empty) : Code Empty Empty :=
  host c point (fun _ => true) coinArity.emb (fun _ => .code nextWord) nofun G

/-- The host puts out what `g` returns on the tape. -/
theorem tracks_readingTape {c P m l n Φ} (first : Prepares {} c P m l n Φ) {τ : Fin T → Word}
    (tape : ∀ M, Φ M → ∀ i : Fin T, M (words n + words 1 + 1 + i) = τ i) {G : Prog (Adjoin Empty) Empty} {B}
    {g : Comp coinArity.qsig (BitVec 1)}
    (guest : ∀ M, Φ M → G.Delivers .steps coinArity.qsig n (readWords M 0 (words n)) g B) :
    (readingTape c G).assemble.Tracks .steps noOracle 0 0 (.start [m] l) ((simulate onTape 0 g (.ofFn τ)).map (·.1))
      Puts (hostBound (readingTape c G) 1 m P B 4) :=
  tracks_host first shaped_coin rfl concludes_point guest rfl nofun fun _ e r =>
    ⟨AtCoin n,
      { r with
        answer := r.answer.trans (by simp [Lengths.answer, Lengths.query, LenExpr.eval, words])
        head := r.query.ge
        tape i := r.query ▸ (tape _ e (i.cast List.length_ofFn)).trans (List.getElem_ofFn _).symm },
      fun _ _ h => h.toEnding,
      fun | none, _, _, _, h => (serves_nextWord h).frame fun _ _ _ h _ => ⟨h.1, fun _ => h.2⟩, nofun⟩

/-- A language in P holds, on the input followed by a random string, each verdict as often as `G` gives it in time. -/
theorem exists_taped {G : Prog (Adjoin Empty) Empty} (cl : G.Classical) (c : ℕ) : ∃ K ∈ Machine.P, ∃ d,
    ∀ (x : List Bool) (f : BitVec 1 → ℝ), (∀ y, 0 ≤ f y) →
      mean (G.timed coinArity [x.length] 0 (poly c x.length) (inputWords x) 1) f ≤
        Ex (uniform (Fin (poly d x.length) → Bool)) fun r => f (verdictBit K (x ++ .ofFn r)) := by
  obtain ⟨d, long⟩ : ∃ d, ∀ n, 64 * (words n + words 1 + 1 + poly c n) ≤ poly d n := PolyBd.le_poly (by poly_bd)
  obtain ⟨B, hB, first⟩ := prepares_feed (splitter d) {}
  obtain ⟨K, hK, clock⟩ := exists_clocked_language (P := (readingTape (feed (splitter d) {}) G).assemble)
    (classical_host (classical_feed ..) cl (fun _ => by simp) trivial)
    (polyBd_hostBound (readingTape (feed (splitter d) {}) G) 1 .var hB (.poly c) (.const 4))
  refine ⟨K, hK, d, fun x f pos => ?_⟩
  rw [mean_eq_Ex (Classical.timed _ _ _ _ _ _ cl) f _ (within_timed ..),
    ← (isUniform_words x (by omega) (long x.length)).Ex_eq]
  refine Ex_mono _ fun r => ?_
  unfold valueOn; split
  case h_2 => exact pos _
  next y sim =>
  obtain ⟨out, den, len, mem⟩ := den_splitter x (.ofFn r) (List.length_ofFn ..)
  have inside (i : Fin (poly c x.length)) : words x.length + words 1 + 1 + i < words (x ++ List.ofFn r).length := by
    have := long x.length
    simp [words_eq] at *; omega
  have guest : G.Delivers .steps coinArity.qsig x.length (inputWords x)
      (G.timed coinArity [x.length] 0 (poly c x.length) (inputWords x) 1) (poly c (x ++ List.ofFn r).length) :=
    delivers_timed.mono_bound (poly_mono c (by simp))
  have run := tracks_readingTape (n := x.length) (len ▸ first den :)
    (fun M e i => (mem M e).2 _ (inside i) (by omega)) fun M e => by rw [(mem M e).1]; exact guest
  rw [sim] at run
  rw [clock _ _ run]

end Coins

open Coins

variable {p : ℕ → ℝ} {L : Language Bool}

open Classical in
/-- What is won with the coin is decided by a language in P on the input followed by a random string. -/
public theorem WonBy.exists_predicate (h : WonBy .classical p (decision L)) : ∃ K ∈ Machine.P, ∃ c, ∀ x : List Bool,
    p x.length ≤ (Pr (uniform (Fin (poly c x.length) → Bool)) fun r => x ++ List.ofFn r ∈ K ↔ x ∈ L : ℚ) := by
  obtain ⟨G, c, cl, good⟩ := wonBy_decision.1 h
  obtain ⟨K, hK, d, taped⟩ := exists_taped cl c
  exact ⟨K, hK, d, fun x => (good x).trans ((taped x _ fun _ => by positivity).trans_eq (Ex_verdictBit x))⟩

end Crypto.Complexity

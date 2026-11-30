/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Chance
public import Crypto.Machine.Metered
public import Crypto.Words.PolyBd

/-! # How to show and how to use that a program decides a language -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Quantum
open scoped PolyBd

variable {k : Model} {p : ℕ → ℝ} {K : Language Bool}

/-! ## Models -/

/-- Only the classical model sets a condition. -/
public theorem Model.admits_iff {Ω Ξ : Type} {P : Prog Ω Ξ} : k.Admits P ↔ (k = .classical → P.Classical) := by
  cases k <;> simp [Admits, Prog.Classical]

/-- What keeps programs classical keeps their model. -/
public theorem Model.Admits.imp {Ω Ξ Ω' Ξ' : Type} {P : Prog Ω Ξ} {Q : Prog Ω' Ξ'} (h : k.Admits P)
    (classical : P.Classical → Q.Classical) : k.Admits Q :=
  admits_iff.2 fun e => classical (admits_iff.1 h e)

/-! ## Deciding, in terms of the chance of the verdict -/

/-- The strings of all lengths are all strings. -/
public theorem forall_strings {Φ : (n : ℕ) → Strings n → Prop} :
    (∀ n x, Φ n x) ↔ ∀ x : List Bool, Φ x.length ⟨x, rfl⟩ :=
  ⟨fun h _ => h .., by rintro h _ ⟨x, rfl⟩; exact h x⟩

/-- To win is to halt in time with the verdict often enough. -/
public theorem wonBy_decision : WonBy k p (decision K) ↔ ∃ (P : Prog (Adjoin Empty) Empty) (c : ℕ), k.Admits P ∧
    ∀ x : List Bool, p x.length ≤
      chance (P.timed coinArity [x.length] 0 (poly c x.length) (inputWords x) 1) (verdictBit K x) := by
  simp only [WonBy, forall_strings, successProb_decision]

/-- To solve is to do so and always to keep to the time. -/
public theorem solvedBy_decision : SolvedBy k p (decision K) ↔ ∃ (P : Prog (Adjoin Empty) Empty) (c : ℕ), k.Admits P ∧
    (∀ n, P.Within coinArity [n] 0 (poly c n)) ∧ ∀ x : List Bool, p x.length ≤
      chance (P.timed coinArity [x.length] 0 (poly c x.length) (inputWords x) 1) (verdictBit K x) := by
  simp only [← successProb_decision]
  exact exists₂_congr fun P c => and_congr_right fun _ => ⟨fun h => ⟨fun n => (h.uses n).time, fun _ => h.success ..⟩,
    fun h => ⟨fun n => uses_time_iff.2 (h.1 n), forall_strings.2 h.2⟩⟩

/-- The same for a program that does not use the coin. -/
public theorem solves_withCoin_iff {Q : Prog Empty Empty} {T : ℕ → ℕ} :
    Q.withCoin.Solves (decision K) (fun n => { time := T n }) p ↔ (∀ n, Q.Within .empty [n] 0 (T n)) ∧
      ∀ x : List Bool, p x.length ≤ Machine.outProb Q (T x.length) x (verdictBit K x) := by
  simp only [← successProb_withCoin]
  exact ⟨fun h => ⟨fun n => within_withCoin.1 (h.uses n).time, fun _ => h.success ..⟩,
    fun h => ⟨fun n => uses_time_iff.2 (within_withCoin.2 (h.1 n)), forall_strings.2 h.2⟩⟩

/-! ## From steps to time -/

/-- What a program delivers in polynomially many steps it delivers in polynomial time. -/
public theorem exists_time_of_delivers {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : ℕ → Arity Ω Ξ}
    (price : ∀ n, (ar n).prices = 1) (P : Prog Ω Ξ) {B : ℕ → ℕ} (hB : PolyBd B) : ∃ c, ∀ n,
      (∀ {l} {t : Comp _ (BitVec 1)}, P.Delivers .steps (ar n).qsig n l t (B n) →
        Refines Eq t (P.timed (ar n) [n] 0 (poly c n) l 1)) ∧
      ∀ {t : List Word → Comp _ (BitVec 1)}, (∀ l, (t l).Total) →
        (∀ l, P.Delivers .steps (ar n).qsig n l (t l) (B n)) → P.Within (ar n) [n] 0 (poly c n) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ n, P.length + wt n + (1 + 1) * B n ≤ poly c n := PolyBd.le_poly (by poly_bd)
  have cheap n o : (ar n).prices o ≤ 1 := (congrFun (price n) o).le
  exact ⟨c, fun n => ⟨fun h => h.refines_timed (cheap n) (hc n),
    fun total h => within_of_tracks (fun l _ => total l) (fun l _ => h l) (cheap n) (hc n)⟩⟩

/-- A program wins if it follows, in polynomial time, a computation that mostly returns the verdict. -/
public theorem wonBy_of_delivers {P : Prog (Adjoin Empty) Empty} (hP : k.Admits P) {B : ℕ → ℕ} (hB : PolyBd B)
    (h : ∀ x : List Bool, ∃ t, P.Delivers .steps coinArity.qsig x.length (inputWords x) t (B x.length) ∧
      p x.length ≤ chance t (verdictBit K x)) : WonBy k p (decision K) := by
  obtain ⟨c, time⟩ := exists_time_of_delivers (fun _ => prices_coin) P hB
  refine wonBy_decision.2 ⟨P, c, hP, fun x => ?_⟩
  obtain ⟨t, follows, good⟩ := h x
  exact good.trans (meanUnder_le_of_refines _ _ ((time _).1 follows))

end Crypto.Complexity

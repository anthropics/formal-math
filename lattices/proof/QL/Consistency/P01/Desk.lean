/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Consistency.Runs.Refused
import QL.P01.Desk.Host
import QL.Close.Letters.Close
import QL.Tree.Bits

/-! # The host with a desk: what its clauses refuse -/

public section

namespace QL.Common

open Crypto Letter

variable {I J α β : Type} [Enc I] [Enc J] [Enc α] [Enc β]

/-- CONSISTENCY of `SolvesByLetters`: the program that never halts does not meet it, if every query has an answer in
`L'` and these answers keep to the bound `u`. -/
theorem not_solvesByLetters_spin {O : I → Type} [∀ y, Enc (O y)] [Enc.Injective I] [∀ y, Enc.Injective (O y)] {x : α}
    {L L' : OracleClass I O} [L'.Total] {u ok} {good : β → Prop} {N}
    (short : ∀ q, ∀ μ ∈ L' q, ∀ y, some y ∈ μ.support → bitSize y ≤ u q) : ¬SolvesByLetters spin x L L' u ok good N :=
  fun h => not_vegasByLetters_spin short h.steps

/-- A run that halts with possible answers has written a `good` output, if at least `b` bits are read, however long the
`good` objects may be. -/
theorem SolvesByLetters.writes {O : I → Type} [∀ y, Enc (O y)] {P} {x : α} {L L' : OracleClass I O} {u ok}
    {good : β → Prop} {N} (h : SolvesByLetters P x L L' u ok good N) : ∃ b, ∀ m ≥ b, ∀ 𝒪 T,
      ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 m,
        (∃ u, AnswersFit L (fun _ => u) r.side.base.log) → r.halted → ∃ y, good y ∧ Says r.out y :=
  h.sure.imp fun _ sure m wide 𝒪 T r run kept halted => ((sure 𝒪 T m r run kept).2 halted).2.imp
    fun _ ⟨isGood, short, spelt⟩ => ⟨isGood, spelt (short.trans_le wide)⟩

variable {O : I ⊕ J → Type} [∀ y, Enc (O y)] {B g tray x}

/-- CONSISTENCY of `Relays`: the coins of the program are coins of the host, in the same order. -/
theorem Letter.Relays.coins (h : Relays O B g tray x) : g.log.Sublist x.log := by
  induction h with
  | start => rfl
  | coin _ ih => exact ih.cons_cons _
  | send _ _ ih | hand _ _ ih => exact ih
  | pass _ _ _ _ ih | run _ _ _ _ _ ih => exact ih.trans ((List.sublist_append_right ..).filterMap _)

/-- The program that never halts answers no message: the tray never holds a message to the second oracle with an
answer. -/
theorem Letter.Relays.not_run_spin [Enc.Injective (I ⊕ J)] (h : Relays O spin g tray x) {y : J} (sent : tray.1 = bitsOf
    (.inr y : I ⊕ J)) :
    tray.2 = none := by
  induction h with
  | start | send => rfl
  | coin _ ih => exact ih sent
  | @hand _ _ l _ _ _ _ ih => cases l; exacts [rfl, nomatch ih sent]
  | @pass _ _ l _ _ _ _ _ _ same => cases l; exacts [rfl, nomatch bitsOf_injective (same.symm.trans sent)]
  | run _ _ _ halts => exact (not_haltsAfter_spin halts).elim

/-- A program that solves by letters halts with some oracle, having written a good output. -/
theorem SolvesByLetters.exists_run {O : I → Type} [∀ y, Enc (O y)] [Enc.Injective I] [∀ y, Enc.Injective (O y)]
    {P} {x : α} {L : OracleClass I O} [L.Total] {k ok} {good : β → Prop} {N}
    (h : SolvesByLetters P x L L (fun _ => k) ok good N)
    (short : ∀ q, ∀ μ ∈ L q, ∀ y, some y ∈ μ.support → bitSize y ≤ k) (m : ℕ) : ∃ 𝒪 T,
      ∃ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 m,
        AnswersFit L (fun _ => k) r.side.base.log ∧ r.halted := by
  obtain ⟨K, speaks, kept⟩ := exists_speaks L
  have ends := (OracleLaw.terminates_iff (m := m)).1 (h.steps K speaks (kept _ short)).terminates
  by_contra! never
  have zero (T) : (K.law.mean (m := m) P [(wordsOf x).length] T (wordsOf x) fun _ => 1) = 0 := by
    rw [OracleLaw.mean, ite_eq_left h.classical]
    refine ENNReal.tsum_eq_zero.2 fun t => mul_eq_zero.2 (or_iff_not_imp_left.2 fun occurs => ?_)
    refine ENNReal.iSup_eq_zero.2 fun 𝒪 => ?_
    obtain ⟨r, only, weight⟩ := runsWith_classical h.classical [(wordsOf x).length] T (wordsOf x) 𝒪 m
    have run := only ▸ List.mem_singleton_self r
    rw [only]
    by_cases side : r.side = t
    · simp [weight, never 𝒪 T r run (side ▸ kept _ short t occurs)]
    · simp [side]
  simp [zero] at ends

/-- CONSISTENCY of `HostsLetters`: a «host» that does not depend on `G` is none. -/
theorem not_hostsLetters {K : ℕ → Prog Empty Empty → Prog (Adjoin (Adjoin Empty)) Empty → _} {c : ℕ → ℕ} :
    ¬HostsLetters (fun e R _ B => K e R B) c := fun h => by
  let L : OracleClass (Bool ⊕ Bool) fun _ => Bool := fun _ => {.pure (some true)}
  have short (q) (μ) (law : μ ∈ L q) (y : Bool) (_ : some y ∈ μ.support) : bitSize y ≤ 8 := by cases y <;> decide
  obtain ⟨R, a, room⟩ := Poly.exists_dtime (x := fun _ : Unit => true) (sz := fun _ => 8) (f := fun _ => (1 : ℕ))
    (.const 1) ((PBd.const 8).of_le fun _ => by decide)
  have solves (v : Bool) : ∃ N, SolvesByLetters (K 0 R.det .nil) true (fun q => L (.inl q)) (fun q => L (.inl q))
      (fun _ => 8) ⊥ (· = v) N := by
    obtain ⟨s, closes⟩ := exists_gambler (u := fun _ _ => 0) (x := fun _ : Unit => true)
      (I := fun _ => Bool ⊕ Bool) (O := fun _ _ => Bool) (t := fun _ => .pure v) (ans := fun _ _ => ⊤)
      (.pure (.const v)) .bool
    obtain ⟨executes, begun, gambles⟩ := closes () L nofun
    have steps := (gambles (fun _ => 8) 0 nofun).vegas 0 (by simp) (by simp [Alg.events])
    have outer := SolvesByLetters.of_text (ok := ⊥) (good := (· = v)) (b := 64) (s.1.classical_oracleWith _) executes
      begun nofun (fun _ => id) steps (fun y _ => by cases y <;> decide)
    rw [zero_add, one_mul, ← Nat.cast_pow] at outer
    have given : Consulting 0 R.det s.1.oracle .nil true L L (fun _ => 8) ⊥ ⊥ (· = v) (fun _ => ()) _ (fun _ => _)
        (fun _ => 0) 1 _ 0 :=
      ⟨outer, rfl, fun _ => outer.steps.calls _, nofun, nofun, fun _ => le_rfl,
        fun y => ⟨_, rfl, short (.inr y) _ rfl⟩, nofun, ⟨_, room ()⟩, by decide, fun y _ => by cases y <;> decide⟩
    exact ⟨_, (h.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ given (by simp) (outer.steps.calls _)).1⟩
  obtain ⟨_, one⟩ := solves true
  obtain ⟨_, zero⟩ := solves false
  obtain ⟨b, yes⟩ := one.writes
  obtain ⟨b', no⟩ := zero.writes
  have : OracleClass.Total fun q => L (.inl q) := ⟨fun _ => ⟨_, rfl⟩⟩
  obtain ⟨𝒪, T, r, run, kept, halted⟩ := one.exists_run (fun q => short (.inl q)) (b + b')
  obtain ⟨_, rfl, first⟩ := yes _ le_self_add 𝒪 T r run ⟨_, kept⟩ halted
  obtain ⟨_, rfl, second⟩ := no _ le_add_self 𝒪 T r run ⟨_, kept⟩ halted
  cases eq_of_marked_prefix first second

end QL.Common

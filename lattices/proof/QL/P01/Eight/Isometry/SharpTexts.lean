/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sharp.Circuit.Samples
import QL.P01.Eight.Isometry.Solved
import QL.P01.TwostepSteps
public import QL.P01.Twostep.Enumerate
public import QL.P01.Eight.Isometry.Any
public import QL.Close.Long.Oracle
import QL.Cited.PT18.Execution
import QL.Close.Party.Tabled
public import QL.Quantum.Long.Closings.Closing

/-! # The quantum algorithms of Part 5, from the four kinds of circuits that they execute -/

public section

open QL.Iso (T)

namespace QL.Sharp

open Alg QL.Pair

/-- The circuits are executed as long circuits. -/
abbrev Circuits : Type 1 := Five.Calls runSig

namespace Circuits

variable (𝒞 : Circuits)

/-- They are the circuits of the paper, with their sizes and spaces. -/
structure Good [Lagrange.Program] : Prop where
  draw : Draws 𝒞.draw
  coin : Coins 𝒞.coin
  gen : genTask.Solves 𝒞.gen (fun q => q.query.sz) fun _ => 1
  split : split2Task.Solves 𝒞.split (fun q => Four.szK q.2 q.1.rank q.1.query.Rsq) fun _ => 1
  runs_gen : AnswersOn (fun q => Five.circuits (.inr (.inl q))) 𝒞.gen
  runs_split : AnswersOn (fun q => Five.circuits (.inr (.inr q))) 𝒞.split
  squares : Lagrange.squaresTask.Solves 𝒞.squares 1 1

/-- The answer to a call of any of the four kinds. -/
@[expose] def run : ∀ q, Alg runSig (Five.circuitSig.Answer q) := either (either 𝒞.draw 𝒞.coin) (either 𝒞.gen 𝒞.split)

/-- The algorithm `t q` becomes `t' q` if its calls are answered. -/
@[expose] def Via {S : Interface} (t : ∀ q, Alg Five.circuitSig (S.Answer q)) (t' : ∀ q, Alg runSig (S.Answer q)) :
    Prop :=
  ∀ q, (t q).subst 𝒞.run = t' q

section
open Five
variable {𝒞} {S S' : Interface} {t : ∀ q, Alg circuitSig (S.Answer q)} {t' : ∀ q, Alg runSig (S.Answer q)}

theorem Via.subst (h : 𝒞.Via t t') {α : Type} (u : Alg S α) : (u.subst t).subst 𝒞.run = u.subst t' :=
  (subst_subst ..).trans (congrArg (u.subst ·) (funext h))

theorem Via.answeredBy (h : 𝒞.Via t t') (u : ∀ q, Alg S (S'.Answer q)) : 𝒞.Via (answeredBy u t) (answeredBy u t') :=
  fun q => congrArg (tick.bind fun _ => ·) (h.subst (u q))

theorem Via.either {s : ∀ q, Alg circuitSig (S'.Answer q)} {s' : ∀ q, Alg runSig (S'.Answer q)} (h : 𝒞.Via t t')
    (h' : 𝒞.Via s s') : 𝒞.Via (either t s) (either t' s') := by
  rintro (q | q)
  exacts [h q, h' q]

theorem via_draw : 𝒞.Via calls.draw 𝒞.draw := fun _ => rfl
theorem via_coin : 𝒞.Via calls.coin 𝒞.coin := fun _ => rfl
theorem via_gen : 𝒞.Via calls.gen 𝒞.gen := fun _ => rfl
theorem via_split : 𝒞.Via calls.split 𝒞.split := fun _ => rfl
theorem via_dual : 𝒞.Via calls.dual 𝒞.dual := via_draw.answeredBy _
theorem via_frames : 𝒞.Via calls.frames 𝒞.frames := via_split.answeredBy _
theorem via_any : 𝒞.Via calls.any 𝒞.any := via_gen.answeredBy _
theorem via_groups : 𝒞.Via calls.groups 𝒞.groups := via_gen.answeredBy _
theorem via_tw : 𝒞.Via calls.tw 𝒞.tw := (via_dual.either via_groups).answeredBy _
theorem via_osh : 𝒞.Via calls.osh 𝒞.osh := via_tw.answeredBy _
theorem via_twIsoms : 𝒞.Via (S := twIsomSig) calls.twIsoms 𝒞.twIsoms := fun _ => via_tw.subst _
theorem via_oshIsoms : 𝒞.Via (S := oshIsomSig) calls.oshIsoms 𝒞.oshIsoms := fun _ => via_twIsoms.subst _
theorem via_units : 𝒞.Via (S := unitsSig) calls.units 𝒞.units := fun _ => via_frames.subst _

variable [Lagrange.Program]

theorem via_hull : 𝒞.Via calls.hull 𝒞.hull := (via_dual.either (via_coin.answeredBy _)).answeredBy _
theorem via_summands : 𝒞.Via calls.summands 𝒞.summands := (via_hull.either via_split).answeredBy _
theorem via_decompose : 𝒞.Via calls.decompose 𝒞.decompose := via_summands.answeredBy _

end

private theorem asks_answered {S S' : Interface} {α : Type} {u : Alg S' α} {t : ∀ q, Alg S (S'.Answer q)} {ok}
    (h : ∀ q, (t q).Asks ⊤ ok) : (tick.bind fun _ => u.subst t).Asks ⊤ ok :=
  .bind .tick fun _ _ => .subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial) fun q _ => h q

namespace Good

variable [Lagrange.Program] {𝒞} (h : 𝒞.Good)
include h

theorem answersOn : AnswersOn Five.circuits 𝒞.run Five.kind := by
  have samples := h.draw.answersOn.add ((AnswersOn.coins h.coin).numbered 1) fun _ _ => zero_ne_one
  have groups := (h.runs_gen.numbered 2).add (h.runs_split.numbered 3) fun _ _ => by decide
  refine (samples.add groups ?_).mono ?_ ?_
  · rintro (_ | _) (_ | _) <;> simp
  all_goals rintro ((_ | _) | (_ | _)) <;> rfl

open scoped Function in
/-- A program that executes `t'` executes `t`, its calls being runs of the circuits of the paper, by plans that depend
on the numbers `ps i` and on `key i` only if this holds of the levels `Λ i`. -/
theorem exists_books {ι : Type} {ps : ι → List ℕ} {key : ι → BinaryTree} {Λ : ι → Set ℕ}
    (levels : Long.Levels (Eq on fun i => (ps i, key i)) Λ) : ∃ books : Books, ∀ i {P input} {α : Type}
      {t : Alg Five.circuitSig α} {t' : Alg runSig α} {m : ℕ} {spells : BitVec m → α → Prop}, t.subst 𝒞.run = t' →
      (∀ B, Long.Sees B (Λ i) → Executes .empty ⊤ (ps i) input P (t'.Shown (Long.display B)) spells) →
        Five.Follows P (ps i) input t spells (books (ps i) (key i)).1 := by
  obtain ⟨books, booked⟩ := Long.exists_books h.answersOn levels
  refine ⟨books, fun i => ?_⟩
  exact fun same run => booked i (same ▸ run)

open scoped Function in
/-- The same for a program that executes the algorithm of Proposition 39.3 at the level `Λ i` and that of Theorem 39.6
at the level `Λ' i`: they run circuits of different kinds. -/
theorem exists_books_then {ι : Type} {ps : ι → List ℕ} {key : ι → BinaryTree} {Λ Λ' : ι → Set ℕ}
    (levels : Long.Levels (Eq on fun i => (ps i, key i)) Λ ∧ Long.Levels (Eq on fun i => (ps i, key i)) Λ') :
    ∃ (books : Books) (n : _) (read : _), ∀ i, ∃ B B', Long.Sees B (Λ i) ∧ Long.Sees B' (Λ' i) ∧
      let D := Display.onInputs Five.circuits (m := n) read ((books (ps i) (key i)).1 ∘ Five.kind)
      (∀ q l o, (𝒞.hull q).Shown (Long.display B) l o → (Five.calls.hull q).Shown D l o) ∧
        ∀ q l o, (𝒞.any q).Shown (Long.display B') l o → (Five.calls.any q).Shown D l o := by
  obtain ⟨books, n, read, found⟩ := Long.exists_books_by_kind h.answersOn (Λ := fun kind => if kind < 2 then Λ else Λ')
    fun _ => iteInduction (fun _ => levels.1) fun _ => levels.2
  refine ⟨books, n, read, fun i => ?_⟩
  obtain ⟨B, sees, shown⟩ := found i (Λ i)
  obtain ⟨B', sees', shown'⟩ := found i (Λ' i)
  refine ⟨B, B', sees, sees', fun q _ _ hull => shown ?_ (via_hull q ▸ hull),
    fun q _ _ any => shown' ?_ (via_any q ▸ any)⟩
  · refine asks_answered ?_
    rintro (_ | _) <;> exact asks_answered fun _ => .ask subset_rfl
  · exact asks_answered fun _ => .ask subset_rfl

theorem solves_dual : dualTask.Solves 𝒞.dual (fun q => T 0 1 q.m 1) fun q => T 0 1 q.m 1 := h.draw.solves_dual

theorem solves_units : unitsTask.Solves 𝒞.units (fun q => leadAt (kForm q.G) q.r q.R) fun _ => 1 :=
  two_units h.split

theorem solves_hull : Eight.hullTask.Solves 𝒞.hull (fun q => T 0 1 q.r 1) fun q => T 0 1 q.r 1 :=
  Eight.solves_hull h.solves_dual h.squares

theorem solves_any : ∃ᵈ C : ℕ, Eight.anyTask.Solves 𝒞.any (·.steps C 1) 1 :=
  have ⟨C, solves⟩ := Eight.solves_any
  ⟨C, solves h.gen⟩

theorem solves_summands : summandsTask.Solves 𝒞.summands (fun q => T 0 (kOf q.L q.N) q.r 1) fun q => T 0 1 q.r 1 :=
  Eight.solves_summands h.solves_hull h.split

theorem solves_decompose : blocksTask.Solves 𝒞.decompose (fun q => T 0 q.m q.m 1) fun q => T 0 1 q.m 1 :=
  Eight.solves_decompose h.solves_summands

theorem solves_groups : groupsTask.Solves 𝒞.groups (fun q => q.toGen.sz) fun _ => 1 := (Pair.solves_groups h.gen).1

theorem solves_tw : twTask.Solves 𝒞.tw (fun q => T 0 q.m q.m 1) fun q => T 0 1 q.m 1 :=
  Pair.solves_tw h.solves_dual h.solves_groups

theorem solves_osh : oshTask.Solves 𝒞.osh (fun q => T 0 q.m q.m 1) fun q => T 0 1 q.m 1 := Pair.solves_osh h.solves_tw

end Good

end Circuits

/-- There are such circuits, if the program for [PT18] has the source `s` and the exponents `e`, `C`. -/
theorem exists_circuits [F : Lagrange.Program] (s : Tape.Source) (e C : ℕ) (hs : s.oracle = F.prog) (he : e = F.e)
    (hC : C = F.C) : ∃ 𝒞 : Circuits, 𝒞.Good :=
  have ⟨draw, hd⟩ := exists_draws; have ⟨coin, hc⟩ := exists_coins; have ⟨gen, hg, lg⟩ := exists_solves_gen
  have ⟨split, hp, ls⟩ := exists_solves_split2
  ⟨⟨draw, coin, gen, split⟩, hd, hc, hg, hp, lg, ls,
    Lagrange.solves_execution hc e C he hC
      ((congrArg (ProgramTable.Listed _ <| Machine.louder ·) hs).mp (s.listed .louder _ _))⟩

end QL.Sharp

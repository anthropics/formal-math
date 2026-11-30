/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Interp.Coin
public import QL.Run.Party.Texts.Computing
import QL.Close.Party.Next
import QL.Close.Short.ToPoly
import QL.Prob.Uniform.Coins

/-! # The run of a given program is an efficient text -/

public section

namespace QL

open Crypto ProgramTable Cryptography Process

variable {Γ : Ctx}

namespace Cryptography

variable {S : Interface} {α β : Type} [Enc α] [Enc β] {x : α} {l : List Snapshot} {y : β}

@[simp] theorem Process.party_passing : (passing x l y : Text S β).party = ret y := by
  have (l : List Snapshot) : (l.mapM (step []) : Text S _).party = ret l := by induction l <;> simp [*]
  simp [passing, this]

@[simp] theorem Process.answered_passing {S' : Interface} (h : ∀ q, Text S' (S.Answer q)) :
    answered h (passing x l y) = passing x l y := by simp [passing]

theorem Code.Run.answered {S' : Interface} {P : Code} {t : Text S β} (run : P.Run x t) (h : ∀ q, Text S' (S.Answer q)) :
    P.Run x (t.answered h) :=
  have ⟨l, y, states, maps, e⟩ := run
  ⟨l, y, states, maps, e ▸ answered_passing h⟩

theorem Code.Draw.answered {S' : Interface} {P : Code} {t : Text S β} (run : P.Draw x t)
    (h : ∀ q, Text S' (S.Answer q)) :
    P.Draw x (t.answered h) :=
  have ⟨_, runs, e⟩ := run
  ⟨_, fun r hr => (runs r hr).answered h, e ▸ answered_draw ..⟩

theorem Process.certain_passing : (passing x l y : Text S β).Certain :=
  (certain_step _ x).bind fun _ => (Certain.mapM (certain_step []) l).bind fun _ => certain_step _ y

theorem Process.always_passing : Always (passing x l y) y := ⟨certain_passing, by simp [passing]⟩

variable {P : Code}

/-- The run of `P` on `x`, if it writes `y`. -/
@[expose] noncomputable def Code.ran (P : Code) (x : α) (y : β) : Text S β := passing x (course P.prog x) y

theorem Code.always_ran : Always (P.ran x y) y := always_passing

theorem _root_.QL.Maps.unique [Enc.Injective β] {V C} {y' : β} (h : Maps V C x y) (h' : Maps V C x y') : y = y' :=
  Option.some.inj ((Common.said_eq_some.2 (h _ _ (gives_wordsOf x)).2).symm.trans
    (Common.said_eq_some.2 (h' _ _ (gives_wordsOf x)).2))

theorem _root_.QL.PolyTime.tabulates {V C} (time : PolyTime V C) : Tabulates V (course V (α := α)) := fun x =>
  (course_spec time.classical (time.halts (length_wordsOf_pos x))).1

theorem _root_.QL.PolyTime.output_course {V C} (time : PolyTime V C) (maps : Maps V C x y) :
    output (course V x) = enc y :=
  (course_spec time.classical (time.halts (length_wordsOf_pos x))).2 _ (enc y) (maps _ _ (gives_wordsOf x)).2

theorem Code.run_ran (time : PolyTime P.prog P.C) (maps : Maps P.prog P.C x y) : P.Run x (P.ran x y : Text S β) :=
  ⟨_, y, time.tabulates x, maps, rfl⟩

end Cryptography

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {ex : Γ.ι → Bool} {A : ∀ i, AllowedAnswers (S i ⊞ markSig)} {x : ∀ i, α i} {y : ∀ i, β i} {P : Code}

theorem PolyTime.poly_course {V C} [tabled : Tabled nofun V] (time : PolyTime V C) (hx : Poly Γ x) :
    Poly Γ fun i => course V (x i) :=
  .course ((tabled.poly Γ).congr fun _ => congrArg (table · V) (funext nofun)) hx (hx.un_wordBits.bd.pow C)
    (fun _ => time.classical) fun _ => time.halts (length_wordsOf_pos _)

/-- The output is read off the last state of the run. -/
theorem PolyTime.of_course {V C} (time : PolyTime V C) (maps : ∀ i, Maps V C (x i) (y i)) (hx : Poly Γ x)
    (states : Poly Γ fun i => course V (x i)) : Poly Γ y :=
  (states.output.of_enc fun i => time.output_course (maps i)).resize <| (hx.un_wordBits.bd.pow C).of_le fun i =>
    (leafCount_le_length_bitsOf _).trans
      (by simpa using (Nat.le_succ _).trans (maps i _ _ (gives_wordsOf _)).2.length_le)

theorem EffI.passing {l : Γ.ι → List Snapshot} (hx : Poly Γ x) (hl : Poly Γ l) (hy : Poly Γ y) :
    EffI Γ ex A fun i => passing (x i) (l i) (y i) := by poly [Process.passing]

/-- The program is run once; the output is obtained from the states. -/
theorem EffI.passing_share {l : Γ.ι → List Snapshot} (hx : Poly Γ x) (hl : Poly Γ l)
    (hy : ∀ {Q}, Poly (Γ.ext (fun _ => List Snapshot) Q) (fun p => l p.1) → Poly (Γ.ext _ Q) fun p => y p.1) :
    EffI Γ ex A fun i => Process.passing (x i) (l i) (y i) :=
  .share hl fun states => .passing hx.weaken states (hy states)

/-- The run of a given program on inputs on which it writes `y i`; the input is formed once. -/
theorem EffI.run [Tabled nofun P.prog] (time : PolyTime P.prog P.C) (hx : Poly Γ x)
    (maps : ∀ i, Maps P.prog P.C (x i) (y i)) :
    EffI Γ ex A fun i => P.ran (x i) (y i) :=
  .share hx fun input =>
    .passing_share input (time.poly_course input) (time.of_course (fun p => maps p.1.1) input.weaken)

end QL

namespace QL.Cryptography.Code

open Process

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {P : Code}
  [ProgramTable.Tabled nofun P.prog]

omit [ProgramTable.Tabled nofun P.prog] in
theorem Computes.run {y : ∀ i, β i} (h : P.Computes x y) {S} (i) : P.Run (x i) (P.ran (x i) (y i) : Text S _) :=
  run_ran h.1 (h.2 i)

/-- A program that samples `K`, as a text. -/
theorem Samples.exists_draw {K : ∀ i, PMF (β i)} (h : P.Samples x K) :
    ∃ R, Sampling (.given x) R K ∧ ∀ i, P.Draw (x i) (R i) := by
  obtain ⟨f, ⟨time, maps⟩, law⟩ := h
  have onTape : ExactText ((Ctx.given x).ext (fun _ => List Bool) fun i r => r ∈ (coins (polyIn P.c (x i))).support)
      fun p => P.ran (x p.1, p.2.1) (f p.1 p.2.1) :=
    .run time (.mk Poly.given.weaken .var) fun p => maps ⟨p.1, p.2.1, length_of_mem_coins p.2.2⟩
  exact ⟨fun i => draw (coins (polyIn P.c (x i))) fun r => P.ran (x i, r) (f i r),
    ⟨fun i => by simp only [law i, law_draw, always_ran.law]; rfl, .draw (.coins (polyU_polyIn .given P.c)) onTape⟩,
    fun i => ⟨_, fun r hr => run_ran time (maps ⟨i, r, hr⟩), rfl⟩⟩

end QL.Cryptography.Code

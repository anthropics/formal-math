/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Interp.Passage
import QL.Close.Short.ToPoly
public import QL.Given.Programs.Basic

/-! # A program with coin and oracle as a text that records its states -/

public section

namespace QL.Common

open Cryptography Alg ProgramTable

section
variable {I α γ : Type} {O : I → Type} [Enc I] [Dec I] [∀ x, Enc (O x)] [Enc α] [Enc γ] [Dec γ]

variable (O) in
/-- The query is read from the word and put to the oracle; the answer is written as a word. -/
@[expose] def putWord {W : ℕ} (q : BitVec W) : Text (askSig I O) (BitVec W) := (askWord O q).given

variable (O γ) in
/-- The program `P`, told `u` and given `x`, as a party that records the states of `P`. -/
@[expose] noncomputable def PolyOracleProgram.journal (P : PolyOracleProgram) (u : ℕ) (x : α) :
    Text (askSig I O) (Option γ) :=
  (statewise (putWord O (W := P.wide u x)) P.prog [(wordsOf x).length, u] (wordsOf x) (P.time (wordsOf x).length u)
    (P.wide u x)).bind fun o => .ret (o.bind fun r => readOut (bitList r))

variable (O γ) in
/-- The same as a text. -/
@[expose] noncomputable def PolyOracleProgram.stepwise (P : PolyOracleProgram) (u : ℕ) (x : α) :
    Alg (Ask I O) (Option γ) :=
  (P.journal γ O u x).text.subst Process.noting

variable {P : PolyOracleProgram} {u : ℕ} {x : α}

theorem PolyOracleProgram.party_journal : (P.journal γ O u x).party = P.party γ O u x := by
  simp only [journal, Process.party_bind, party_statewise, putWord, Process.party_given, Process.party_ret]
  rfl

theorem PolyOracleProgram.wp_stepwise (E : Fn (Ask I O)) (f) :
    (P.stepwise γ O u x).wp E 0 f = (P.text γ O u x).wp E 0 f :=
  (Process.wp_noting ..).trans (by rw [party_journal]; rfl)

theorem PolyOracleProgram.asked_stepwise {ans q} (h : (P.stepwise γ O u x).Asked ans q) :
    (P.text γ O u x).Asked ans q := by
  have asked := Process.asked_noting _ h
  rwa [party_journal] at asked

theorem PolyOracleProgram.dist_stepwise {bd : I → ℕ} {𝒪 : RandomFunction I O} (hb : ∀ y, P.wide u x ≤ bd y) :
    (P.stepwise γ O u x).Dist (askLaws bd 𝒪.spec) (P.law γ u x 𝒪) := fun f =>
  (wp_stepwise ..).trans (dist_text hb f)

/-- The text is the run of the program, if that halts in time. -/
theorem PolyOracleProgram.runAs_stepwise (halts : P.Halts u x) : P.RunAs u x (P.stepwise γ O u x) := by
  intro es y run
  obtain ⟨l, o, _, played, last, rfl⟩ := Process.shown_noting_bind run
  obtain ⟨rfl, rfl⟩ := SeenBy.ret last
  have query (q l a) (asked : SeenBy (openly ⊤) (putWord O (W := P.wide u x) q) l a) :
      ∃ l', l = l'.map .inl ∧ seenAs (fun _ => writeAns (P.wide u x)) ⟨some none, q, a⟩ l' := by
    obtain ⟨l, o, _, call, last, rfl⟩ := shown_bind.1 asked
    obtain ⟨rfl, rfl⟩ := shown_pure.1 last
    exact ⟨[.inr ⟨_, o⟩], (List.append_nil l).trans (openly_query call).2, _, o, rfl, fun _ hq => hq.read.symm, rfl⟩
  obtain ⟨c, passage, rfl⟩ := (Faithful.of_tosses (fun _ _ => openly_note) (fun _ _ => openly_coin) (fun _ => rfl)
    query).passage (halts _ _ (gives_wordsOf x)) played
  refine ⟨c, (List.append_nil l).symm ▸ passage, fun y => ?_⟩
  rw [Option.bind_some, readOut_eq]
  exact said_eq_some

end

variable {Γ : Ctx} {I α γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Dec (I i)] [∀ i x, Enc (O i x)]
  [∀ i x, Dec (O i x)] [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] {bd : ∀ i, I i → ℕ} {u : Γ.ι → ℕ}
  {x : ∀ i, α i}

private theorem runs_putWord {W : Γ.ι → ℕ} (hW : PolyU Γ W) (hI : PolyDec Γ I) (hr : Readable Γ O bd fun _ _ => True) :
    Cryptography.Runs (Γ.ext (fun i => BitVec (W i)) fun _ _ => True) (fun p => (shortAns (bd p.1)).add ⊤)
      fun p => putWord (O p.1) p.2.1 :=
  have query : Poly (Γ.ext (fun i => BitVec (W i)) fun _ _ => True) fun p => (readQuery p.2.1 : I p.1) := by
    poly [poly_readQuery]
  (Cryptography.Runs.query (S := fun p : (Γ.ext (fun i => BitVec (W i)) fun _ _ => True).ι =>
    askSig (I p.1) (O p.1) ⊞ markSig)
    (Poly.sigEnc_inl query) ((small_short hr.bound).le (Ctx.Le.refl.ext.cut query fun _ => trivial))).bind
    (fun _ _ _ => trivial) (.ret (poly_writeAns hW.weaken⁺ .var)) fun _ _ _ => rfl

/-- A program with coin and oracle is a fast text, with the records of its states. -/
theorem PolyOracleProgram.fast_stepwise (P : PolyOracleProgram) (hu : PolyU Γ u) (hx : Poly Γ x) (hI : PolyDec Γ I)
    (hγ : PolyDec Γ γ) (hr : Readable Γ O bd fun _ _ => True) :
    Fast Γ bd fun i => P.stepwise (γ i) (O i) (u i) (x i) := by
  refine .of_brisk ?_ hr
  have width : Poly Γ fun i => UnaryNumber.mk (P.wide (u i) (x i)) := P.poly_wide hu hx
  have wide : PolyU Γ fun i => P.wide (u i) (x i) := width
  have run := runs_statewise P.prog (ans := fun i => shortAns (bd i)) (f := fun i => putWord (O i))
    (by poly) (pbd_told hu hx) hx.wordsOf wide wide (P.polyU_time hu hx)
    (runs_putWord wide hI hr)
  exact (runs_readOut run wide hγ).brisk_noting (small_short (hr.mono fun _ _ _ => trivial).bound)

end QL.Common

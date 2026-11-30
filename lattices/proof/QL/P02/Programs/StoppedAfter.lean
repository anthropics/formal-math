/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Programs.Stopped
public import QL.Close.Words.Untold
import QL.Close.Party.Tabled

/-! # Programs that compute the number `u` in their bounds and can be run inside another text

A host interprets such a program: its table is computed from the rows of its two codes (`MadeGuest.listed`). -/

public section

namespace QL.Common

open Crypto ProgramTable Machine

/-- A classical program that is made from a text, behind the guest that finds `u`. -/
abbrev MadeGuest : Type := Ticker × Made

/-- The program `s.2.oalg.after s.1`; the exponents are written out, so that they are read without the text. -/
@[expose] def MadeGuest.oalg (s : MadeGuest) : PolyOracleProgram :=
  ⟨(s.2.oalg.after s.1).prog, s.2.e, s.2.C + s.1.2 + 1⟩

theorem MadeGuest.untold (s : MadeGuest) : s.oalg.Untold := rfl

/-- CLOSING, classical with an oracle: the program computes `u`. -/
theorem Fast.exists_madeGuest {ι : Type} {u : ι → ℕ} {α γ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)]
    [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)]
    {x : ∀ i, α i} {bd : ∀ i, I i → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))} (h : Fast (told u x) bd t)
    (hu : Poly (.given x) u) : ∃ᵈ s : MadeGuest, ∀ i, Carries s.oalg (u i) (x i) (bd i) (t i) :=
  h.exists_untold hu

theorem MadeGuest.listed (s : MadeGuest) (num : Adjoin Names ⊕ Empty → Option ℕ) :
    Listed num (louder s.oalg.prog) := by
  let φ (P : Prog (Adjoin Empty) Empty) : Prog (Adjoin Names) Empty := louder ((silence P).mapNames Empty.elim id)
  have hφ := ((Respells.renameCalls (Ξ := Empty) id).comp (.mapNames (Empty.elim : _ → Names))).comp .louder
  let xc := Tape.extHand (Prog.tame .nil)
  have guest : Spelled φ num (takeSite.run (s.1.1.prog xc) (.reg 3)) :=
    .guest _ (congrArg List.dedup (s.1.1.calls_prog xc)) (s.1.1.listed .id _ xc)
      (hφ.nil ▸ hφ.text _ _ _ (fun o => (takeSite.h o).emit) (fun o => (takeSite.hq o).emit) _ _ _ nofun)
  obtain ⟨_, -, taken⟩ := (Spelled.const φ num _).seq hφ (guest.seq hφ (.const φ num lowerC.lift))
  have text : louder s.oalg.prog = (φ erasing).andThen (((φ (s.1.1.handing .nil)).andThen (φ tallying)).andThen
      (louder s.2.oalg.prog)) := by
    rw [show s.oalg.prog = _ from Bounded.prog_after .., before_andThen, before_eq, before_eq,
      Respells.louder.andThen, Respells.louder.andThen]
    exact (congrArg (fun P => (φ erasing).andThen (P.andThen (louder s.2.oalg.prog)))
      (hφ.andThen (s.1.1.handing .nil) tallying) :)
  exact text.symm ▸ (Listed.const num _).andThen ((taken.andThen (.const num _)).andThen (s.2.listed num))

/-- OPENING, time. -/
theorem MadeGuest.fast_clocked {Γ : Ctx} {I α γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Dec (I i)]
    [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] {bd : ∀ i, I i → ℕ}
    {u : Γ.ι → ℕ} {x : ∀ i, α i} (s : MadeGuest) (hu : PolyU Γ u) (hx : Poly Γ x) (hI : PolyDec Γ I)
    (hγ : PolyDec Γ γ) (hr : Readable Γ O bd fun _ _ => True) :
    Fast Γ bd fun i => s.oalg.clocked (O i) (γ i) (u i) (x i) :=
  have classical := Bounded.classical_after s.1 (s.2.host.classical_oracleWith .nil)
  .of_brisk (PolyOracleProgram.brisk_clocked classical hu hx hI hγ hr.bound.bd (s.listed _)) hr

/-- The program plays a known code of the tree machine, behind a known guest that finds `u`. -/
@[expose] def PolyOracleProgram.IsMadeGuest (P : PolyOracleProgram) : Prop := ∃ᵈ s : MadeGuest, s.oalg = P

theorem MadeGuest.isMadeGuest (s : MadeGuest) : s.oalg.IsMadeGuest := ⟨s, rfl⟩

end QL.Common

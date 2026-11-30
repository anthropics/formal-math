/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Host.Device.Spelled
public import QL.Close.Words.Classical
public import QL.Close.Party.Code
public import QL.Machine.Table.Linked

/-! # The tables of the programs that the closings assemble are computed from the rows of their code -/

public section

namespace QL

open Crypto ProgramTable

/-- The small machine: all of it is short but the text that writes the heap. -/
private theorem Pointer.listed {Ω : Type} (num : Ω ⊕ Empty → Option ℕ) (table : List (Rule Ω)) (z : Packed) :
    Listed num (program table z) :=
  have short {c} := Spelled.const id num c
  Spelled.assemble _ .id _ (.seq .id (short.seq .id (short.seq .id (short.seq .id (.seq .id
    ((Machine.spelled_text .id (fun i => by cases i <;> rfl) le_rfl).seq .id short) short)))) short)

private theorem Pointer.calls_program {Ω : Type} (table : List (Rule Ω)) (z : Packed) :
    calls (program table z) = calls (program table ([], 0)) := by
  have none (l) : calls (spell l : Asm.Code Ω Empty).text = [] := by
    induction l with
    | nil => rfl
    | cons i _ ih => exact (calls_seq ..).trans (by rw [ih]; cases i <;> rfl)
  have steps (a k) : calls (Tape.inc a k : Asm.Code Ω Empty).text = [] := by
    induction k with
    | zero => rfl
    | succ _ ih => exact (calls_seq ..).trans ih
  simp only [program, machine, load, calls_assemble, calls_seq, none, steps]

/-- The host with stacks: all of it is short but the small machine. -/
theorem Tape.Source.listed {Ω Ω' : Type} {φ : Prog Ω Empty → Prog Ω' Empty} {f} (hφ : Respells φ f)
    (num : Ω' ⊕ Empty → Option ℕ) (s : Tape.Source) (xc : Tape.Ext Ω) : Listed num (φ (s.prog xc)) := by
  have silent := (Respells.renameCalls (Ξ := Empty) (id : Adjoin Ω → _)).comp hφ
  have short {c} := Spelled.const (fun P => φ (silence P)) num c
  rw [Tape.Source.prog, Tape.Source.loud, Tape.Source.voiced, Tape.hostProgram]
  let site := obeying s.width xc.loud recordC
  exact Spelled.assemble _ silent _ (short.seq silent (.seq silent (short.seq silent (.seq silent
    (.guest _ (congrArg List.dedup (Pointer.calls_program ..)) (Pointer.listed _ _ _) (s := site) (silent.nil ▸
      silent.text _ site.emb _ (fun o => (site.h o).emit) (fun o => (site.hq o).emit) _ _ _ nofun)) short)) short))

/-- The names that the program calls do not depend on its code. -/
theorem Tape.Source.calls_prog {Ω : Type} (s : Tape.Source) (xc : Tape.Ext Ω) :
    calls (s.prog xc) = calls (Tape.Source.prog ⟨.nil, s.width⟩ xc) := by
  have silent := Respells.renameCalls (Ξ := Empty) (id : Adjoin Ω → _)
  simp only [Tape.Source.prog, Tape.Source.loud, Tape.Source.voiced, Tape.hostProgram]
  exact SameCalls.assemble silent (.seq silent .refl (.seq silent (.seq silent .refl (.seq silent (.guest silent
    ((Pointer.calls_program ..).trans (Pointer.calls_program ..).symm) _ _ nofun) .refl)) .refl))

theorem Common.Made.listed (s : Common.Made) (num : Adjoin Machine.Names ⊕ Empty → Option ℕ) :
    Listed num (Machine.louder s.oalg.prog) := s.host.listed .louder _ _

end QL

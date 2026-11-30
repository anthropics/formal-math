/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QLStatement.Base.Machine.OverGates
import QL.Quantum.GateSets.Wording
import QL.Quantum.Texts.Gates.Kit
import QL.Extract.Closed

/-! # Statements over every admitted set of gates

A program that writes or runs circuits over a set of gates is a function of finite data on the set: a table of words
(paper 1) or a kit (papers 2 and 3). -/

namespace QL.GateSet

/-- The sets of gates of Definition A.8 of paper 1; the set `nine` with its table. -/
def OverElementary (P : GateSet → BinaryTree → Prop) : Prop := OverAll Elementary nine nineTable P

theorem OverElementary.of_tables {P : GateSet → BinaryTree → Prop} (h : ∀ 𝒢 table, 𝒢.Worded table → P 𝒢 table) :
    OverElementary P :=
  ⟨fun 𝒢 elementary => elementary.exists_worded.imp (h 𝒢), elementary_nine, h _ _ worded_nine⟩

/-- The standard sets of gates; the gates of the machine and their inverses with their kit. -/
def OverStandard (P : GateSet → Kit → Prop) : Prop := OverAll Standard machine machineKit P

theorem OverStandard.of_kits {P : GateSet → Kit → Prop} (h : ∀ 𝒢 (kit : Kit), kit.Fits 𝒢 → P 𝒢 kit) :
    OverStandard P :=
  ⟨fun 𝒢 standard => standard.exists_kit.imp (h 𝒢), standard_machine, h _ _ machineKit_fits⟩

/-- `l` lists the gates of `𝒢`, each with its number of qubits. -/
def Lists (𝒢 : GateSet) (l : List (Σ k, Matrix (BitVec k) (BitVec k) ℂ)) : Prop :=
  List.ofFn (fun g => ⟨𝒢.arity g, 𝒢.mat g⟩) = l

open Crypto.Gate Matrix

theorem nine_lists : nine.Lists [⟨_, x.mat⟩, ⟨_, h.mat⟩, ⟨_, t.mat⟩, ⟨_, cnot.mat⟩, ⟨_, ccx.mat⟩,
    ⟨_, controlledHadamard⟩, ⟨_, phase16⟩, ⟨_, t.matᴴ⟩, ⟨_, phase16ᴴ⟩] := rfl

theorem machine_lists : machine.Lists [⟨_, x.mat⟩, ⟨_, h.mat⟩, ⟨_, s.mat⟩, ⟨_, t.mat⟩, ⟨_, cnot.mat⟩, ⟨_, ccx.mat⟩,
    ⟨_, s.matᴴ⟩, ⟨_, t.matᴴ⟩] := rfl

end QL.GateSet

#named

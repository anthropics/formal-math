/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import QL.Tactic.Small

/-! # Cosets of a subgroup of an abelian group -/

public section

namespace QL

open Pointwise

variable {A : Type*} [AddCommGroup A] {L : Submodule ℤ A} {t v w : A}

theorem add_modEq (t : A) (hv : v ∈ L) : t + v ≡ t [SMOD L] := SModEq.sub_mem.2 (by simpa using hv)

theorem sub_modEq (t : A) (hv : v ∈ L) : t - v ≡ t [SMOD L] := SModEq.sub_mem.2 (by simpa using hv)

theorem modEq_iff_exists : w ≡ t [SMOD L] ↔ ∃ y ∈ L, w = t + y :=
  ⟨fun h => ⟨w - t, SModEq.sub_mem.1 h, by simp⟩, fun ⟨_, hy, e⟩ => e ▸ add_modEq t hy⟩

theorem mem_of_modEq (h : w ≡ t [SMOD L]) (ht : t ∈ L) : w ∈ L := SModEq.zero.1 (h.trans (SModEq.zero.2 ht))

theorem modEq_smul_iff {c : ℤ} : w ≡ t [SMOD c • L] ↔ ∃ y ∈ L, w = t + c • y := by
  simp only [modEq_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨_, ⟨y, hy, e⟩, h⟩ => ⟨y, hy, e ▸ h⟩, fun ⟨y, hy, h⟩ => ⟨_, ⟨y, hy, rfl⟩, h⟩⟩

theorem modEq_two_iff : w ≡ t [SMOD (2 : ℤ) • L] ↔ ∃ y ∈ L, w = t + 2 • y := by
  simp only [modEq_smul_iff, two_smul]

theorem modEq_of_smul {c : ℤ} (h : w ≡ t [SMOD c • L]) : w ≡ t [SMOD L] := h.mono (L.smul_le_self_of_tower c)

end QL

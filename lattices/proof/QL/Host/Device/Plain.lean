/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Prologue
public import QL.Machine.Text.Tame

/-! # The programs of plain devices host nothing -/

public section

namespace QL.Machine.Device

open Crypto

variable {Ω : Type}

theorem Plain.program {D : Device Ω} (h : D.Plain) (c : BinaryTree) : (D.program c).code.hostFree := by
  obtain ⟨_, _, marker, handler, after⟩ := fills_shortest (D := D)
  simp only [Plain, Bool.and_eq_true] at h
  exact below_code.hostFree (marker.hostFree (handler.hostFree (after.hostFree code_bare.2 h.2) h.1.2) h.1.1) rfl

end QL.Machine.Device

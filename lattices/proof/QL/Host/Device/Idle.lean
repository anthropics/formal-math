/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Record

/-! # The device without calls -/

public section

namespace QL.Machine

open Crypto Crypto.Lang

/-- The device that does nothing. -/
@[expose] def idleDevice : Device Empty where
  ar _ := .empty
  H _ _ _ _ _ := .skip
  prices _ := Subsingleton.elim ..
  uniform _ _ _ _ _ := rfl
  light _ _ _ _ _ _ := ⟨zero_le, zero_le, zero_le, zero_le, zero_le⟩
  short := Nat.zero_le _

/-- The same with the recorder. -/
abbrev idleNoting : Device (Adjoin Empty) := idleDevice.noting false

end QL.Machine

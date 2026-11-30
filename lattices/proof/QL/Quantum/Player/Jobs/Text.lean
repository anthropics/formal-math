/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Jobs.Host
public import Crypto.Machine.ClassicalRun
import QL.Tactic.Kernel.Le

/-! # The host for lists of gates has one text, which is short -/

public section

namespace QL.Machine

open Crypto Crypto.Lang

theorem code_host (L M R T K : ℕ) : (host (Θ := noOracle) L M R T K).code = (host (Θ := noOracle) 0 0 0 0 0).code := by
  have gate := code_gateX (Θ := noOracle) M (R + 1) 0 (0 + 1) R.succ_pos Nat.one_pos
  unfold host
  generalize gateX M (R + 1) _ = U, gateX 0 (0 + 1) _ = U' at *
  same_code

theorem short_host : Handlers.Short (Θ := fun _ => noOracle) host := by kernel_le

end QL.Machine

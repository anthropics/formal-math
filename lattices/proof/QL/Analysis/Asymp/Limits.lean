/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Rat.Cast.OfScientific

/-! # The rounded binary logarithm tends to infinity -/

public section

open Filter Topology

theorem Nat.tendsto_clog : Tendsto (Nat.clog 2) atTop atTop :=
  (Nat.clog_monotone 2).tendsto_atTop_atTop fun b => ⟨2 ^ b, (Nat.clog_pow 2 b one_lt_two).ge⟩

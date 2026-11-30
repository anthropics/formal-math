/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Library.Run
import QL.Named.Library.Closing
import QL.Close.Law.Outputs
import QL.Close.Memory.Stored
import QL.Close.Memory.Plug
import QL.Complexity.Class
import Mathlib.Data.Set.Finite.List
import QL.Given.Turing.Oracle
import QL.Host.Oblivious.Fits
import QL.Host.Oblivious.Library
import QL.Host.Oblivious.Univ
import QL.Host.Rounds.Sweep
import QL.Host.Told.Counting
import QL.Machine.Events.Plans
import QL.Machine.Runs.Bounded

/-! # The data of the theorems on the trusted machine, hosts with memory and given programs -/

extract_folders QL.Run QL.Machine QL.Host QL.Close QL.Given QL.Complexity

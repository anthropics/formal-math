/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Library.Data
import QL.Named.Library.Parties
import QL.Quantum.Density.Mass
import QL.Quantum.Density.Read
import QL.Quantum.Density.Unitary
import QL.Quantum.GateSets.ClassicalAdvice
import QL.Quantum.GateSets.Extend
import QL.Quantum.GateSets.Solovay.Net
import QL.Quantum.GateSets.Wording
import QL.Quantum.GateSets.Words.Compile
import QL.Quantum.Ops.Calls.Chain
import QL.Quantum.Ops.Calls.FillPoly
import QL.Quantum.Ops.Calls.Oracle
import QL.Quantum.Ops.Typed.Basic
import QL.Quantum.Player.Branches.Seen
import QL.Quantum.Player.Device
import QL.Quantum.Player.Jobs.Text
import QL.Quantum.Registers.Binary
import QL.Quantum.Staged.Carrying.Calling
import QL.Quantum.Staged.Long.Cells
import QL.Quantum.Staged.Long.Nested
import QL.Quantum.Staged.Long.RowTrial
import QL.Quantum.Staged.Long.Run
import QL.Quantum.Staged.Long.Scaled
import QL.Quantum.Staged.Long.Total
import QL.Quantum.Staged.LongRules.Socket
import QL.Quantum.Staged.Unitary
import QL.Quantum.Stream.Term.Stepped
import QL.Quantum.Uniform.Near
import QL.Quantum.Uniform.Staged.Hadamard
import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Uniform.Template.Acts
import QL.Quantum.Uniform.Template.Flat

/-! # The data of the theorems on gates, uniform families, streamed and staged circuits -/

extract_folders QL.Quantum.Ops QL.Quantum.Registers QL.Quantum.Uniform QL.Quantum.Player QL.Quantum.GateSets
  QL.Quantum.Density QL.Quantum.Stream QL.Quantum.Staged

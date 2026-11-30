/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Library.Closing
import QL.Named.Library.Gates
import QL.Named.Library.Algo
import QL.Quantum.Built.Party.Untold
import QL.Quantum.Built.Prepare.FineOp
import QL.Quantum.Built.Prepare.Quick
import QL.Quantum.Built.Prepare.Regev.Calls
import QL.Quantum.Built.Prepare.Regev.Erasing
import QL.Quantum.Built.Prepare.Regev.Trial
import QL.Quantum.Built.Universal.Applying
import QL.Quantum.Built.Universal.Composition.Calls
import QL.Quantum.Built.Universal.Composition.Pair
import QL.Quantum.Built.Universal.Composition.Sockets
import QL.Quantum.Built.Universal.Composition.Unit
import QL.Quantum.Built.Universal.Untold
import QL.Quantum.Listing.Written.Counted
import QL.Quantum.Texts.Gates.Table
import QL.Quantum.Texts.Calls.HRun
import QL.Quantum.Texts.Close.Written
import QL.Quantum.Texts.Gates.Listed
import QL.Quantum.Texts.Gates.Raise

/-! # The data of the theorems on circuits that are listed, written by texts or applied -/

extract_folders QL.Quantum.Listing QL.Quantum.Texts QL.Quantum.Mixed QL.Quantum.Built.Party QL.Quantum.Built.Universal
  QL.Quantum.Built.Prepare QL.Quantum.Staged.Written

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Folder
import QL.Data.Basic.Grow
import QL.Data.Index.Chunks
import QL.Data.Index.Heap
import QL.Data.Index.Strings
import QL.Data.Number.Root
import QL.Machine.Table.Cost
import QL.Machine.Table.Itinerary
import QL.Machine.Table.Linked
import QL.Machine.Table.Tabled
import QL.Poly.Bound.Quasi
import QL.Poly.Given.Tuple
import QL.Poly.Sizes.Three
import QL.Poly.Sizes.Two
import QL.Poly.Tactic.Reuse.Hold
import QL.Poly.Tactic.Reuse.Unpack
import QL.Poly.Tactic.Size.Search
import QL.Run.Short.Coins
import QL.Run.Short.Lists
import QL.Run.Short.Tower
import QL.Tree.Size.Sets
import QL.Tree.Spells
import QL.Witness.Inputs

/-! # The data of the theorems on bounds, functions in polynomial time, basic data and short runs -/

extract_folders QL.Tree QL.Witness QL.Poly QL.Data.Basic QL.Data.Number QL.Data.Index QL.Run.Short QL.Machine.Table

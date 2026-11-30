/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Basic

/-! # The data of all theorems of a folder

Several files name programs that rest on the same theorems of the library. These are read once, in a file that the
others import. -/

namespace QL.Named

open Lean Meta Elab Command

/-- `extract_folders F₁ F₂ …` is `extract` for the theorems with data in the imported files below the folders. What
cannot be read is left; it is an error only where it is used. -/
elab "extract_folders " folders:ident+ : command => unlimited do
  let header := (← getEnv).header
  let read : M Unit := do
    for file in header.moduleNames, data in header.moduleData do
      if folders.any (·.getId.isPrefixOf file) then
        for info in data.constants do
          if info.isTheorem && !soundAttr.hasTag (← getEnv) info.name.getPrefix then
            if (← roles? info).isSome then discard (translate info.name)
  let (_, s) ← withTransparency .default (read.run {})
  logInfo m!"{s.used.size} read; left: {s.unread.toList}"

end QL.Named

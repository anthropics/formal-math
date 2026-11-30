/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Interface

/-! The interface without queries. -/

@[expose] public section

namespace QL

/-- No query. -/
@[reducible] def noInterface : Interface := ⟨Empty, nofun⟩

/-- There is nothing to write. -/
@[instance_reducible] instance : InterfaceCode noInterface := ⟨nofun, nofun⟩

end QL

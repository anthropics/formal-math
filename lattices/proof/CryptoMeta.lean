/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoMeta.IndexBound

/-! Tactics that import Lean only. The library is compiled to native code (`precompileModules`), which the elaboration
of `Crypto` runs; a file that imports Mathlib cannot stand here. -/

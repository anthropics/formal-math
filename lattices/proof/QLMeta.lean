/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLMeta.Monomial
public import QLMeta.Omega
public import QLMeta.Registry
public import QLMeta.Rule
public import QLMeta.Share

/-! Programs that run while `QL` is compiled and import Lean and `CryptoMeta` only. The library is compiled to native
code (`precompileModules`); a file that imports Mathlib cannot stand here. -/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperDetails.Common.Enumeration
public import PaperDetails.Common.IndexTypes

/-! TRUSTED. Further index types with a fixed order of their elements, beyond `PaperDefs/Common/Encodings` and
`PaperDetails/Common/Enumeration` and `IndexTypes` of both. -/

public section

namespace QL

namespace Enumeration

variable (ι : Type) [Enumeration ι]

instance : Enumeration Unit := ⟨[()], by simp, by simp⟩

instance : Enumeration Empty := ⟨[], by simp, nofun⟩

instance {κ : ι → Type} [∀ i, Enumeration (κ i)] : Enumeration (Σ i, κ i) :=
  ⟨list.sigma fun _ => list, nodup.sigma fun _ => nodup, fun ⟨_, _⟩ => List.mem_sigma.2 ⟨complete _, complete _⟩⟩

/-- Along a bijection. -/
@[expose, reducible] def ofEquiv {α : Type} (e : ι ≃ α) : Enumeration α :=
  ⟨list.map e, nodup.map e.injective, fun a => List.mem_map.2 ⟨e.symm a, complete _, by simp⟩⟩

end Enumeration

/-- `ℤ_q` is listed as `0, 1, …, q - 1` (an instance where a file makes it one). -/
@[expose, instance_reducible] def enumZMod (q : ℕ) [NeZero q] : Enumeration (ZMod q) :=
  .ofEquiv _ (ZMod.finEquiv q).toEquiv

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! # The memory of the store of a guest: a simp lemma for proofs that compute with the machine itself -/

namespace Crypto.Prog

@[simp] public theorem Store.guest_mem (C : Store) (v ℓ lv i : ℕ) :
    (C.guest v ℓ lv).mem i = if i < ℓ then C.mem (v + i) else 0 := by
  show ((readWords C.mem v ℓ)[i]?).getD 0 = _
  split
  · rename_i h; simp [readWords, List.getElem?_range h]
  · rename_i h; rw [List.getElem?_eq_none_iff.2 (by simp [readWords]; omega)]; rfl

end Crypto.Prog

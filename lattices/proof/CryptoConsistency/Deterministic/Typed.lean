/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Strings
public import Crypto.Spec.Solves
import CryptoConsistency.Deterministic.WithoutCoin

/-! # Typed families (`PolyComputable`) and string functions -/

namespace Crypto.Complexity

open Prog

variable {m : LenExpr} {f : (n : ℕ) → BitVec n → BitVec (m.eval n)}

section
variable {C : Prog Empty Empty} {T : ℕ → ℕ} (out : ∀ x, Machine.Outputs C x (strFn m f x) (T x.length))
include out

/-- The time covers the length of the strings. -/
public theorem length_le_of_outputs (n : ℕ) : m.eval n ≤ T n := by
  simpa [strFn] using (out (.replicate n false)).short

/-- A program that puts out the strings of a typed family has its values as results. -/
public theorem result_of_outputs (cl : C.Classical) {O} :
    ∀ n x, C.result .empty O [n] (toWords x) (m.eval n) (T n) = f n x :=
  forall_bitVec fun x => (out x).result_eq cl

end

/-- A typed family is computed in polynomial time if and only if its string function is. -/
public theorem polyComputable_iff_str : PolyComputable m f ↔ Machine.PolyTimeStr (strFn m f) := by
  refine ⟨fun ⟨G, c, cl, _, h⟩ => ?_, fun ⟨C, c, cl, time, out⟩ => .of_result cl fun n =>
    ⟨length_le_of_outputs out n, (time n).time, result_of_outputs out cl n⟩⟩
  obtain ⟨d, time, out⟩ := outputs_withoutCoin cl h
  exact ⟨_, d, classical_withoutCoin cl, fun n => uses_time_iff.2 (time n), out⟩

end Crypto.Complexity

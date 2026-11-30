/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Strings
public import ConsistencyDefs.Turing
import CryptoConsistency.Deterministic.Typed
import CryptoConsistency.MachineToTuring.Programs
import CryptoConsistency.TuringToMachine.InSpace
import CryptoConsistency.TuringToMachine.InTime

/-! # The machine computes the functions that Turing machines compute -/

namespace Crypto.Complexity

/-! ## A Turing machine follows a classical program without oracles, for any time and space -/

section
variable {P : Prog Empty Empty}

/-- A Turing machine, which depends on the program alone, follows a classical program in time `T S³` and space `S²`,
input and output added. -/
public theorem turing_simulates_machine (cl : P.classical) : ∃ (A : Turing.TM2ComputableAux Bool Bool) (C : ℕ),
    ∀ x y T (S : ℕ), Machine.Outputs P x y T S →
      TM2.Outputs A x y (C * ((x.length + T + y.length + 1) * (x.length + S + y.length + 1) ^ 3))
        (C * (x.length + S + y.length + 1) ^ 2) :=
  (MachineToTuring.exists_turing cl).imp fun _ => .imp fun _ follows _ _ _ _ out => follows out

/-- In terms of the time alone: `T⁴` steps, stacks of height `T²`. -/
public theorem turing_simulates_machine_time (cl : P.classical) : ∃ (A : Turing.TM2ComputableAux Bool Bool) (C : ℕ),
    ∀ x y T, Machine.Outputs P x y T →
      TM2.Outputs A x y (C * (x.length + T + 1) ^ 4) (C * (x.length + T + 1) ^ 2) :=
  have ⟨A, C, h⟩ := turing_simulates_machine cl
  ⟨A, C * 16, fun x y T out => (h x y T T out.inTime).mono
    (MachineToTuring.bounds_of_le out.short).1 (MachineToTuring.bounds_of_le out.short).2⟩

end

/-! ## Polynomial time and space -/

/-- The machine and Turing machines compute the same string functions in polynomial time. -/
public theorem polyTimeStr_iff {f : List Bool → List Bool} : Machine.PolyTimeStr f ↔ TM2.PolyTimeStr f :=
  ⟨MachineToTuring.polyTimeStr, TuringToMachine.polyTimeStr⟩

/-- The machine and Turing machines compute the same string functions in polynomial space. -/
public theorem polySpaceStr_iff {f : List Bool → List Bool} : Machine.PolySpaceStr f ↔ TM2.PolySpaceStr f :=
  ⟨MachineToTuring.polySpaceStr, fun h => (TuringToMachine.polySpaceExpTimeStr h).polySpaceStr⟩

/-- A typed family is `PolyComputable` if and only if a Turing machine computes its strings in polynomial time. -/
public theorem polyComputable_iff {m : LenExpr} {f : (n : ℕ) → BitVec n → BitVec (m.eval n)} :
    PolyComputable m f ↔ TM2.PolyTimeStr (strFn m f) :=
  polyComputable_iff_str.trans polyTimeStr_iff

/-- The coin adds nothing to `PolyComputable`: a classical program without oracles has the value as its result. -/
public theorem polyComputable_iff_withoutCoin {m : LenExpr} {f : (n : ℕ) → BitVec n → BitVec (m.eval n)} :
    PolyComputable m f ↔ ∃ (C : Prog Empty Empty) (c : ℕ), C.classical ∧ ∀ n, m.eval n ≤ poly c n ∧
      C.Uses .empty [n] { time := poly c n } ∧
        ∀ x, C.result .empty (Empty.rec _) [n] (toWords x) (m.eval n) (poly c n) = f n x :=
  ⟨fun h => have ⟨C, c, cl, time, out⟩ := polyComputable_iff_str.1 h
      ⟨C, c, cl, fun n => ⟨length_le_of_outputs out n, time n, result_of_outputs out cl n⟩⟩,
    fun ⟨_, _, cl, h⟩ => .of_result cl fun n => ⟨(h n).1, (h n).2.1.time, by convert (h n).2.2⟩⟩

end Crypto.Complexity

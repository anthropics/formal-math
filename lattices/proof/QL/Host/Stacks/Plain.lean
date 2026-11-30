/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Source
public import QL.Host.Stacks.World

/-! # Deterministic programs -/

public section

namespace QL

open Crypto Tape

/-- The deterministic program, with the subroutine `A`. -/
@[expose] def Tape.Source.detWith (s : Source) (A : Prog Empty Empty) : Prog Empty Empty := s.prog (extDet A.tame)

/-- The deterministic program. -/
@[expose] def Tape.Source.det (s : Source) : Prog Empty Empty := s.detWith .nil

theorem Tape.Source.classical_detWith (s : Source) (A : Prog Empty Empty) : (s.detWith A).Classical :=
  s.classical_prog (classical_extDet A.classical_tame)

/-- The host for the code; the first exponent is the number of its stacks. -/
@[expose] def Machine.Source.host (s : Machine.Source) : Tape.Source := ⟨s.code, s.a.1⟩

/-- The classical program. -/
@[expose] def Machine.Source.plain (s : Machine.Source) : Prog Empty Empty := s.host.det

theorem Machine.Source.classical_plain (s : Machine.Source) : s.plain.classical := s.host.classical_detWith _

end QL

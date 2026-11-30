/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P02.Inner.Facts
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 2, Facts 2.1 and A.1 (b), and paper 3, Fact 1.1: the algorithms, as named programs

Nothing is assumed. -/

namespace QL.P02

open End

/-- Fact 2.1 (a) to (d), and the exponent of the time; P03 Fact 1.1 (a) to (c). -/
def progBases : (Fin 4 → Machine.Source) × ℕ from exists_basisAlgorithms

/-- P02 Fact 2.1 (a) to (d), the computations; P03 Fact 1.1 (a) to (c). -/
theorem progBases_spec : BasisAlgorithms (fun i => (progBases.1 i).plain) progBases.2 := by named

/-- Fact A.1 (b), first sentence, and the exponent of the time. -/
def progRational : (Fin 8 → Machine.Source) × ℕ from exists_rationalArguments

/-- P02 Fact A.1 (b), rational arguments. -/
theorem progRational_spec : RationalArguments (fun i => (progRational.1 i).plain) progRational.2 := by named

/-- Fact A.1 (b), second sentence, for a program `V` that approximates the arguments in time `β^C`. -/
def progReal (V : Crypto.Prog Empty Empty) (C : ℕ) : (Fin 3 → Machine.Source) × ℕ from exists_realArguments V C

/-- P02 Fact A.1 (b), real arguments that are approximated. -/
theorem progReal_spec : RealArguments (fun V C i => ((progReal V C).1 i).plain) fun V C => (progReal V C).2 :=
  fun V C ι x d n h le => by named

end QL.P02

#named

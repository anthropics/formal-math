/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Ball.Wide
import QL.P01.Ideal.Steps
import QL.Extract.Closed
import QL.Named.Library.Quantum

/-! # Paper 1, Part 4: the steps that assert an algorithm, of named programs -/

namespace QL

/-- Definition 26.2: the inputs that give a field. -/
theorem NumberFields.fieldsCovered_named : NumberFields.FieldsCovered := NumberFields.fieldsCovered

/-- The program of Lemma 29.8 (b), with its constant. -/
def NumberFields.innerFinder : Machine.Source × ℕ from NumberFields.lem_inner
/-- Lemma 29.8 (b). -/
theorem NumberFields.inner_named :
    NumberFields.LemInner NumberFields.innerFinder.1.plain NumberFields.innerFinder.2 := by named

/-- The program of Proposition 30.1. -/
def IntLat.secondHalver : Long.Source × ℕ from IntLat.prop_secondShape

/-- The program for its further steps, with its constant. -/
def IntLat.secondSelector : Tape.Source × ℕ from IntLat.secondShape_steps

/-- Proposition 30.1. -/
theorem IntLat.secondShape_named : IntLat.PropSecondShape IntLat.secondHalver.1.prog IntLat.secondHalver.2
    ⟨IntLat.secondSelector.1.oracle, IntLat.secondSelector.2⟩ where
  runs := by named
  further := by named

/-- The program of Lemma 30.2. -/
def NumberFields.sumFinder : Long.Resumed × ℕ from NumberFields.lem_positive

/-- The program for its further steps, with its constant. -/
def NumberFields.sumTester : Tape.Source × ℕ from NumberFields.positive_steps

/-- Lemma 30.2. -/
theorem NumberFields.positive_named :
    NumberFields.LemPositive NumberFields.sumFinder.1.prog NumberFields.sumFinder.2 NumberFields.devC
    NumberFields.sumTester.1.oracle NumberFields.sumTester.2 where
  runs := by named
  further := by named

/-- The program of Algorithm 30.3. -/
def NumberFields.formFinder : Long.Resumed × ℕ from NumberFields.prop_form
/-- Proposition 30.4 (a) and (b). -/
theorem NumberFields.form_named :
    NumberFields.PropForm NumberFields.formFinder.1.prog NumberFields.formFinder.2 NumberFields.devC := by named

/-- Proof of Theorem 26.3: the expected numbers of executions. -/
theorem NumberFields.idealExecutions_named : NumberFields.IdealExecutions NumberFields.devC :=
  NumberFields.ideal_executions

end QL

#named

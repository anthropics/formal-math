/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartThreeRounding

/-! # Paper 1: the improvement procedure of Proposition 17.9 and Theorem 22.4, of named programs -/

namespace QL.Part3

open Machine

extract exists_descentRuns exists_descentToldRuns

same exists_descentRuns exists_descentToldRuns

/-- The tree program of the improvement procedure and its exponent. -/
abbrev descentData (cs ca : ℕ) := exists_descentRuns.xdata cs ca

/-- The improvement procedure over a rank-two oracle, the number from which its constants are formed, and these. -/
def descender : Tape.Source × ℕ from exists_descentBy (descentData 0 0).1
@[inherit_doc descender] def descenderConst (cs : ℕ) : ℕ :=
  ModuleLattices.constFor descender.2 (cs + answerConst) 0 (descentData cs answerConst).2

private theorem descentRuns_fixed (cs ca : ℕ) (le : answerConst ≤ ca) :
    DescentRuns (descentData 0 0).1 cs ca (descentData cs ca).2 := by
  named exists_descentRuns cs ca (answerConst_spec.mono le),
    (exists_descentRuns.xdata.same11 0 cs (.top ..) 0 ca (.top ..)).fst.out using fun h e => e ▸ h

private theorem descender_spec : ∀ cs ca A, ShortAnswers ca → DescentRuns (descentData 0 0).1 cs ca A →
    (∀ ca' ≥ ca, ∃ A', DescentRuns (descentData 0 0).1 cs ca' A') →
      DescentBy descender.1.oracle cs (ModuleLattices.constFor descender.2 (cs + ca) 0 A) := by named

/-- (Improvement) of Proposition 17.9, with Theorem 22.4: ONE program, whatever `c_s` is. -/
theorem descentBy_named : (∀ cs, DescentBy descender.1.oracle cs (descenderConst cs)) ∧ BothExist :=
  ⟨fun cs => descender_spec cs _ _ answerConst_spec (descentRuns_fixed cs _ le_rfl)
    fun ca le => ⟨_, descentRuns_fixed cs ca le⟩, bothExist⟩

/-- The tree program of the improvement procedure that computes `Θ` and `a₀`, and its exponent. -/
abbrev toldData (cs ca : ℕ) := exists_descentToldRuns.xdata cs ca

/-- This descent over a rank-two oracle, the number from which its constants are formed, and these. -/
def toldDescender : Tape.Source × ℕ from exists_descentToldBy (toldData 0 0).1
@[inherit_doc toldDescender] def toldDescenderConst (cs : ℕ) : ℕ :=
  ModuleLattices.constFor toldDescender.2 (cs + answerConst) 0 (toldData cs answerConst).2

private theorem descentToldRuns_fixed (cs ca : ℕ) (le : answerConst ≤ ca) :
    DescentToldRuns (toldData 0 0).1 cs ca (toldData cs ca).2 := by
  named exists_descentToldRuns cs ca (answerConst_spec.mono le),
    (exists_descentToldRuns.xdata.same11 0 cs (.top ..) 0 ca (.top ..)).fst.out using fun h e => e ▸ h

private theorem toldDescender_spec : ∀ cs ca A, ShortAnswers ca → DescentToldRuns (toldData 0 0).1 cs ca A →
    (∀ ca' ≥ ca, ∃ A', DescentToldRuns (toldData 0 0).1 cs ca' A') →
      DescentToldBy toldDescender.1.oracle cs (ModuleLattices.constFor toldDescender.2 (cs + ca) 0 A) := by named

/-- The same for ONE program that is given `D` and computes `Θ` and `a₀`. -/
theorem descentToldBy_named (cs : ℕ) : DescentToldBy toldDescender.1.oracle cs (toldDescenderConst cs) :=
  toldDescender_spec cs _ _ answerConst_spec (descentToldRuns_fixed cs _ le_rfl)
    fun ca le => ⟨_, descentToldRuns_fixed cs ca le⟩

end QL.Part3

#named

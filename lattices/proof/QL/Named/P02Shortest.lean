/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.P02
import QL.P02.Side.Shortest

/-! # Paper 2: the reductions from search problems that the abstract, the overview and the running text name

Nothing is assumed. -/

namespace QL.P02

open Common End

attribute [local instance] Rounding.bits

/-- `SVP`; `SMP` and `SIVP`; `SAP`. -/
def progSearch : MadeAfter × MadeAfter × MadeAfter from exists_searchFromSis

/-- P02 abstract, after Definition 1.2. -/
theorem progSearch_spec : SearchFromSis cA progSearch.1.oalg progSearch.2.1.oalg progSearch.2.2.oalg := by named

/-- P02 Section 9, before Corollary 9.1. -/
theorem svpFromPerp_named : SvpFromPerp cClass progSearch.1.oalg := svpFromPerp progSearch_spec

/-- P02, after Corollary 9.1. -/
theorem equivalent_named : Equivalent ![progSearch.1.oalg, progSearch.2.1.oalg, progSearch.2.2.oalg, progA₂.oalg]
    ![progWorstSVP₁.oalg, progWorstSIVP₁.oalg, progWorstSMP₁.oalg, progWorstSAP₁.oalg, progWorstCVP₁.oalg] :=
  equivalent progSearch_spec progA_spec.reduces progWorstSVP_spec progWorstSIVP_spec progWorstSMP_spec progWorstSAP_spec
    progWorstCVP_spec

/-- Section 12.3, «Reductions that increase the dimension». -/
theorem raisedDimension_named :
    RaisedDimension progWorstSIVP₂.oalg progWorstSIVP₃.oalg progAverage₁.oalg progAverage₂.oalg :=
  raisedDimension progWorstSIVP_spec progAverage_spec

/-- `SVP` from `SIVP` in a larger dimension. -/
def progLarger : MadeAfter from exists_svpFromLarger

/-- P02 Overview, «Further results». -/
theorem progLarger_spec : SvpFromLarger progLarger.oalg := by named

/-- `SVP` from `SIVP` in the same dimension. -/
def progSame : MadeAfter from exists_svpFromSivp
/-- P02 Theorem B (b), last sentence; P03 Theorem 4.7, last sentence; in all dimensions `n ≥ 2`. -/
theorem progSame_spec : ∀ n₀ ≥ 2, SvpFromSivp n₀ progSame.oalg Rand.cB := by named

/-- `SVP` from Hermite-SVP on random lattices. -/
def progHsvp : MadeAfter from exists_svpFromHsvp

/-- P02 abstract. -/
theorem progHsvp_spec : SvpFromHsvp Rand.cB progHsvp.oalg Rand.cB ∧ SvpFromHsvp 2 progHsvp.oalg Rand.cAll := by named

/-- The data of the quantum programs for the set of gates that `kit` describes. -/
def madeLwe (kit : Kit) : MadeBoxAfter from exists_svpFromLwe Rounding.fast_bits.xdata kit kit.table
@[inherit_doc madeLwe] def madeFromGap (kit : Kit) : MadeBoxAfter × ℕ from
  exists_svpFromGap Rounding.fast_bits.xdata kit kit.table

/-- P02 abstract. -/
theorem svpFromLwe : GateSet.OverStandard fun 𝒢 kit => Rounded (SvpFromLwe 𝒢.Gate (madeLwe kit).prog constC) := by
  refine .of_kits fun 𝒢 kit fits => rounded_bits ?_
  named Rounding.fast_bits, @exists_svpFromLwe using fun fast h => h _ _ fast kit 𝒢 fits

/-- P02 abstract, the last remark on Table 2. -/
theorem svpFromGap : GateSet.OverStandard fun 𝒢 kit =>
    Rounded (SvpFromGap 𝒢.Gate (madeFromGap kit).1.prog (madeFromGap kit).2 constC) := by
  refine .of_kits fun 𝒢 kit fits => rounded_bits ?_
  named Rounding.fast_bits, @exists_svpFromGap using fun fast h => h _ _ fast kit 𝒢 fits

end QL.P02

#named

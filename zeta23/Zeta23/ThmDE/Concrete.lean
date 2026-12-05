/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmDE/Concrete.lean — the concrete FactsDChi instance:
delegates `TraceFactsBase` to `ThmE.concreteTraceFactsBaseChi` and `ab_range` / `sumJ` to
`ThmD.concreteAbRangeD` / `ThmD.concreteSumJD`.
-/
import Zeta23.ThmDE.Traces
import Zeta23.ThmDE.PP
import Zeta23.ThmD.Concrete
import Zeta23.ThmD.ParamsD

noncomputable section

open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace Zeta23

namespace Params

/-- the Params-level χ prime-side traces of 'P.atD T' at height T are the abstract-layer χ-traces
of the D-data (rfl bridges + atD_localFun). -/
theorem atD_trGtildeChi {P : Params} (hP : P.Valid) (κ q : ℕ) (c : ℕ → ℂ) (T : ℝ) :
    ThmE.trGtildeChi (P.atD T) κ q c T = ThmE.trGtChiA κ q c (P.toSetting T) (P.localFunD T) := by
  rw [← ThmE.trGtChiA_concrete (P.atD T) κ q c T, atD_localFun T hP]; rfl

theorem atD_trGtildeSqChi {P : Params} (hP : P.Valid) (κ q : ℕ) (c : ℕ → ℂ) (T : ℝ) :
    ThmE.trGtildeSqChi (P.atD T) κ q c T
      = ThmE.trGt2ChiA κ q c (P.toSetting T) (P.localFunD T) := by
  rw [← ThmE.trGt2ChiA_concrete (P.atD T) κ q c T, atD_localFun T hP]; rfl

end Params

namespace ThmDE

open ThmD ThmE PrimeSide PaperParams

variable (P : Params) (κ q : ℕ) (c : ℕ → ℂ)

/-- the concrete χ-D data: the abstract χ prime-side expressions at the Montgomery–Taylor window
data P.localFunD T, plus J_T [eq:abJ] and the coprime sum. -/
def concreteDataDChi (Z : ZeroConfig) : DataDChi P :=
  { concreteDataChiOf P κ q c P.localFunD Z with
    JT := fun T => 2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y }

variable {P κ q c}

/-- **FactsDChi for the concrete Montgomery–Taylor data of L(s,χ).** -/
theorem concreteFactsDChi {Z : ZeroConfig} (hP : P.Valid) (hq : 1 ≤ q)
    (hcu : CoeffUnimodular q c) (inp : PaperInputsChi κ q c Z)
    (hLoc : ThmD.LocalHypsCoreDEventually P) : FactsDChi q (concreteDataDChi P κ q c Z) :=
  ⟨concreteTraceFactsBaseChi hP hq hcu inp hLoc,
    concreteAbRangeD hP hLoc,
    concreteSumJD hP (sumA2gCoprime q) (ThmDE.sumA2gCoprime_close inp.chebq)⟩

/-- **TracesBoundsDChi for the concrete Montgomery–Taylor window and L(s,χ).** -/
theorem tracesBoundsDChi_concrete {Z : ZeroConfig} (hP : P.Valid) (hq : 1 ≤ q)
    (hcu : CoeffUnimodular q c) (inp : PaperInputsChi κ q c Z)
    (hLoc : ThmD.LocalHypsCoreDEventually P) :
    TracesBoundsDChi P q (concreteDataDChi P κ q c Z).aT (concreteDataDChi P κ q c Z).bT
      (concreteDataDChi P κ q c Z).JT (concreteDataDChi P κ q c Z).trG
      (concreteDataDChi P κ q c Z).trG2 (concreteDataDChi P κ q c Z).Ncnt :=
  tracesBoundsDChi_of_factsDChi _ (concreteFactsDChi hP hq hcu inp hLoc)

end ThmDE
end Zeta23

end

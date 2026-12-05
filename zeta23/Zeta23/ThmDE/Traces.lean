/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmDE/Traces.lean — [eq:ratio-general] for L(s,χ):
thin instantiation of `ThmD.FactsDG` and `ThmD.tracesBoundsDG_of_factsDG` at `ell1f = ell1q q`.
-/
import Zeta23.ThmD.Traces
import Zeta23.ThmE.TracesChi

noncomputable section

namespace Zeta23
namespace ThmDE

open ThmD ThmE

/-- The χ-instance of `ThmD.TracesBoundsDG` (`lam1f = lam1q P q`). -/
abbrev TracesBoundsDChi (P : Params) (q : ℕ) (aT bT JT trG trG2 Ncnt : ℝ → ℝ) : Prop :=
  TracesBoundsDG P (lam1q P q) aT bT JT trG trG2 Ncnt

/-- The data of the χ-D assembly (reuses `ThmD.DataD` with zero pole terms). -/
abbrev DataDChi (P : Params) := ThmD.DataD P

/-- Hypotheses of the window-general χ-[thm:traces] assembly as `ThmD.FactsDG (ell1q q)`. -/
abbrev FactsDChi {P : Params} (q : ℕ) (D : DataDChi P) : Prop :=
  ThmD.FactsDG (ell1q q) D

/-- **[eq:ratio-general] for L(s,χ), assembled via `ThmD.tracesBoundsDG_of_factsDG`.** -/
theorem tracesBoundsDChi_of_factsDChi {P : Params} {q : ℕ} (D : DataDChi P) (h : FactsDChi q D) :
    TracesBoundsDChi P q D.aT D.bT D.JT D.trG D.trG2 D.Ncnt :=
  ThmD.tracesBoundsDG_of_factsDG D h

end ThmDE
end Zeta23

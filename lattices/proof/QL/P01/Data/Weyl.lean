/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Weyl.Full
public import QL.P01.WeylLattice.Basic

/-! # The encoding of `L_ν(U)` (Definition C.7) -/

public section

namespace QL

variable {δ : ℕ} {E : Type} [Field E] [NumberField E]

omit [NumberField E] in
theorem TotPos.ssForm {H : Matrix (Fin δ) (Fin δ) E} (h : TotPos H) (ν : Shape δ) : TotPos (ssForm ν H) :=
  fun v => ssForm_map v H ▸ posDef_ssForm (h v)

instance : WeylFacts := ⟨TotPos.ssForm⟩

@[simp] theorem LatData.weyl_ideal (U : LatData E (Fin δ)) (ν : Shape δ) (Q : SST ν) :
    (U.weyl ν).ideal Q = idealPow U.ideal Q.1.wt := rfl

@[simp] theorem LatData.weyl_T (U : LatData E (Fin δ)) (ν : Shape δ) : (U.weyl ν).T = ssForm ν U.T := rfl

/-- The encoding is that of `L_ν(U)` in the basis `(y_Q)` (Lemma 20.10 (b)). -/
theorem LatData.lat_weyl (U : LatData E (Fin δ)) (ν : Shape δ) : (U.weyl ν).lat = weylFull ν U.lat :=
  HermitianLattice.ext (comapMat_yMat (h := U.h) U.ne).symm (Metric.ext (funext fun v => by
    change (ssForm ν U.T).map v = _
    rw [← ssForm_map v, ssForm]
    congr 2 <;> ext <;> simp))

end QL

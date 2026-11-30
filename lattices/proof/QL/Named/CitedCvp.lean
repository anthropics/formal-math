/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Cited.GMSS99.Closed
import QL.Cited.Mic08.Closed
import QL.Cited.DH11.Closed
import QL.Extract.Closed
import QL.Named.Library.Short

/-! # Cited reductions to and from the closest vector problem, of named programs

Nothing is assumed. The data are programs with the exponents of their times and of the sizes of the answers. -/

namespace QL.Common

/-! ## [GMSS99], Theorem 6, and [DH11], Theorem 2 -/

/-- The reduction from `SVP` to `CVP`. -/
def GMSS99.finder : Tape.Source × ℕ from GMSS99.exists_svp

/-- Nothing is assumed. [GMSS99, Theorem 6], search version. -/
theorem GMSS99.finder_spec : GMSS99.Theorem6Search (asker GMSS99.finder) := by named

/-- The reduction from `CVP` to `SVP`. -/
def DH11.finder : (Tape.Source × ℕ) × ℕ from DH11.exists_cvpSvp

/-- Nothing is assumed. [DH11, Theorem 2]. -/
theorem DH11.finder_spec : DH11.Theorem2 (asker DH11.finder.1) DH11.finder.2 := by named

/-! ## [Mic08], Theorems 2 and 3, Corollaries 4 and 5 -/

namespace Mic08

/-- The reduction from `SMP` to `SVP'`. -/
def minimaByIndex : (Tape.Source × ℕ) × ℕ from exists_smp

/-- Nothing is assumed. [Mic08, Theorem 2]. -/
theorem theorem2_named : Theorem2 (asker minimaByIndex.1) minimaByIndex.2 := by named

/-- The reduction from `SVP'` to `CVP`. -/
def indexByClosest : (Tape.Source × ℕ) × ℕ from exists_svp'

/-- Nothing is assumed. [Mic08, Theorem 3]. -/
theorem theorem3_named : Theorem3 (asker indexByClosest.1) indexByClosest.2 := by named

/-- The reduction from `SMP` and `SIVP` to `CVP`. -/
def minimaByClosest : (Tape.Source × ℕ) × ℕ from exists_smpCvp

/-- Nothing is assumed. [Mic08, Corollary 4]. -/
theorem corollary4_named : Corollary4 (asker minimaByClosest.1) minimaByClosest.2 := by named

/-- The reductions from `SAP` to `SVP'` and to `CVP`. -/
def avoiders : (Tape.Source × ℕ) × (Tape.Source × ℕ) × ℕ × ℕ from exists_sap

/-- Nothing is assumed. [Mic08, Corollary 5], from SAP to SVP', and with Theorem 3 to CVP. -/
theorem corollary5_named : Corollary5 (asker avoiders.1) (asker avoiders.2.1) avoiders.2.2.1 avoiders.2.2.2 := by named

end Mic08

end QL.Common

#named

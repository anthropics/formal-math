/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Lemmas.Trusted.Forms
import QL.P01.Lemmas.Trusted.Stages
import QL.P01.Counts.Theorems.Bits
import QL.P01.Exact.Certificates
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 1, Part 3: Lemmas 15.7 and 17.4, Definition C.7 -/

namespace QL

/-- The program of Lemma 15.7, and its constant. -/
def ModuleLattices.ringChanger : Machine.Source × ℕ from ModuleLattices.exists_modulesOverRing
/-- Lemma 15.7. -/
theorem ModuleLattices.modulesOverRing_named :
    ModuleLattices.ModulesOverRing ModuleLattices.ringChanger.1.plain ModuleLattices.ringChanger.2 := by named

/-- The program of Lemma 17.4, and its constant. -/
def formNormalizer : Machine.Source × ℕ from normal_printed
/-- Lemma 17.4. -/
theorem normal_named : LemNormal formNormalizer.1.plain formNormalizer.2 := by named

/-- Definition C.7 with Lemma 20.10 (b): the encodings that the algorithms of Part 3 use. -/
theorem encodesWeyl_named (k δ : ℕ) (U : LatData (EN k) (Fin δ)) (ν : Shape δ) : Part3.EncodesWeyl U ν :=
  Part3.encodesWeyl U ν

end QL

#named

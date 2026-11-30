/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Command
import QL.Named.PartTwo
import QL.P01.NTRU.PseudoBasis
import QL.P01.NTRU.Trapdoors
import QL.P01.Main.Slopes
import QL.Quantum.Uniform.Rules
import QLStatement.P01.Lemmas.Three.Tower

/-! # Paper 1, 13.5 (a) and the text after 13.4, 13.6 and 13.8: modules in `K^d`, the search NTRU module problem -/

namespace QL.NTRU

/-- The program that computes `g/f` from the line, the program that computes the line from `g/f`, and their constant. -/
def converters : Machine.Source × Machine.Source × ℕ from exists_lineAndElement
/-- Text after Corollary 13.8: the line and the element `g/f` are computed from each other. -/
theorem lineAndElement_named : LineAndElement converters.1.plain converters.2.1.plain converters.2.2 := by named

end QL.NTRU

namespace QL.ModuleLattices

/-- The programs that compute the data of a module from a `ℤ`-basis and from a pseudo-basis, and their constant. -/
def moduleReaders : Machine.Source × Machine.Source × ℕ from exists_dataOfModules
/-- Text after Definition 13.4 and after Corollary 13.6: the data of a module in `K^d` are computed from a `ℤ`-basis and
from a pseudo-basis. -/
theorem dataOfModules_named : DataOfModules moduleReaders.1.plain moduleReaders.2.1.plain moduleReaders.2.2 := by named

/-- Proposition 13.5 (a) and the text after Corollary 13.6, «over `K`»: the programs of Theorems B (b) and D (b) on the
data that these programs write. -/
theorem overK_named : ModGIVPOverK moduleReaders.1.plain solvers.sivp.P moduleReaders.2.2 solvers.sivp.C ∧
    UniqueSVPOverK moduleReaders.2.1.plain solvers.filtration.P solvers.filtration.V moduleReaders.2.2
      solvers.filtration.C :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  ⟨dataOfModules_named.modGIVP all.sivp.2.1, dataOfModules_named.uniqueSVP uniqueSVP_named⟩

end QL.ModuleLattices

#named

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.P02Tests
import QL.Named.Library.Crypto
import QL.Named.Library.Short
import QL.P02.PartThree.Short
import QL.P02.PartThree.Inner.Search
import QLStatement.P02.Lemmas.Three.Coins

/-! # Paper 2, Proposition B.2

Lemma 21.8 and Propositions 21.10 and 21.12 with exact samples name no program: they are the theorems marked `PAPER`
in `QL/P02/PartThree/Inner/Search`. -/

namespace QL.P02

open End Common Crypto

/-- The program that writes the distinguisher of Lemma 20.3 with the comparison that `W` computes. -/
def comparingWriter (kit : Kit) (W : PolyProg) : Machine.Source × ℕ from exists_anyComparison kit W kit.table

/-- The programs of Propositions 22.2 and 23.1 for the choices that the programs `W` compute. -/
def madeBy (kit : Kit) (W : Makers) : MadeBoxAfter × MadeAfter × MadeAfter from exists_anyPrecision kit W kit.table

/-- P02 Proposition B.2, over every set of gates as in Section 19.1. Nothing is assumed. -/
theorem finitePrecision_named : GateSet.OverStandard fun 𝒢 kit =>
    FinitePrecision 𝒢 (fun W => polyProg (comparingWriter kit W)) (fun W => (madeBy kit W).1.prog)
      (fun W => (madeBy kit W).2.1.oalg) (fun W => (madeBy kit W).2.2.oalg) largeC constC constC' 24 :=
  .of_kits fun 𝒢 kit fits =>
    { bounded _ _ _ := Job.Ok.precOf_le
      meets _ := Job.Ok.enough
      enough := Setup.Ok.enough
      solver := ⟨fun W ι β coding x told test compares => by unfold polyProg; named, exists_compares⟩
      search T _ _ := finiteSearch T
      size _ σ' := le_two_pow_leafCount_mul σ'
      iterate := ⟨fun _ _ _ _ => by named, Precision.exists_allowed⟩ }

end QL.P02

#named

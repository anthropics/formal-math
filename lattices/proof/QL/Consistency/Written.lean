/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Compute
import QL.Close.Short.FP
public import QL.Algo.Field.Given.Place
public import Mathlib.LinearAlgebra.Lagrange
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Complexity
public import QLStatement.Base.Model.Access
public import QL.Run.Party.Eff.Laws

/-! # The description that an element of a field or of an order carries costs polynomial time

Inside the algorithms an element is written with the description of its field and a padding. One program for all fields
computes this string, and that of an ideal, from the description and the coordinates; so its length is polynomial in
theirs. The order in which LS19 computes carries nothing else to the routines. -/

public section

namespace QL.Consistency

variable {ι : Type} {K : ι → Type}

open NumberFields in
theorem fp_fieldElement [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)] (x : ∀ i, K i) :
    FP (fun i => ((given (K := K i)).data, coordQ (x i))) x :=
  have input := Poly.given (x := fun i => ((given (K := K i)).data, coordQ (x i)))
  (TableAlg.poly_of_coord (poly_one_of_data input.fst) input.snd).fp

open NumberFields Module in
/-- The HNF basis, by which an ideal is written, is computed from any basis `b`. -/
theorem fp_ideal [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)] {I : ∀ i, FractionalIdealOf (K i)}
    {b : ∀ i, Fin (finrank ℚ (K i)) → K i} (basis : ∀ i, IsIdealBasis (I i) (b i)) :
    FP (fun i => ((given (K := K i)).data, fun j => coordQ (b i j))) I :=
  have input := Poly.given (x := fun i => ((given (K := K i)).data, fun j => coordQ (b i j)))
  have one := poly_one_of_data input.fst
  have family := Poly.lam input.snd.enum_of_fun (TableAlg.poly_of_coord one.weaken (input.snd.weaken.app .var))
  ((poly_spanIdeal one family).congr fun i => spanIdeal_eq (basis i)).fp

open LS in
theorem fp_orderElement [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, CMOrder (K i)]
    (x : ∀ i, K i) : FP (fun i => ((table (K i), starMat (K i)), coordQ (x i))) x :=
  have input := Poly.given (x := fun i => ((table (K i), starMat (K i)), coordQ (x i)))
  (TableAlg.poly_of_coord (poly_one_of_data input.fst.fst input.fst.snd) input.snd).fp

attribute [local instance] LS.Input.action in
open LS Routines in
/-- The generator in LS19, Algorithm 10.10 (ii), is chosen without the Gram matrix. So a method cannot put the short
vector there, which would leave the later algorithms a trivial lattice. -/
theorem generator_input [Routines] (x : Eight.CMData) (U G) :
    generator (.span {(2 : order (input { x with G } U).carrier)}) (input { x with G } U).lattice =
      generator (.span {(2 : order (input x U).carrier)}) (input x U).lattice :=
  congrArg (fun X : Input { x with G } => generator (.span {(2 : order X.carrier)}) X.lattice) (input_gram x U G)

end QL.Consistency

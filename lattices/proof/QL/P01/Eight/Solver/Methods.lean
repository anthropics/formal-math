/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Eight.Solver.InputPoly
public import QL.Cited.LS19.PartPoly
import QL.Cited.LS19.Unity.Poly
public import QL.Cited.LS19.Main.Coprime
public import QL.Cited.LS19.Unity.Gens
public import QL.Cited.LS19.Lattice.Cyclic
public import QL.P01.Eight.Solver.Realize

/-! # Methods for the tasks that LS19 takes from elsewhere -/

public section

namespace QL.LS

/-- The methods of this library. -/
noncomputable instance methods : Routines where
  represent := reduceIn
  represent_spec := reduceIn_sub_mem
  represent_eq := reduceIn_eq
  divide := divMod
  divide_spec fg h := divMod_smul_sub_mem fg h
  prodPow := prodPowMod
  prodPow_spec := prodPowMod_sub_mem
  generator 𝔞 X := findGenerator 𝔞 X
  generator_spec := findGenerator_spec
  unity := unityGens
  unity_spec := @isOfFinOrder_iff_mem_closure
  idempotents := primitiveIdems
  idempotents_nodup := @nodup_primitiveIdems
  mem_idempotents := @mem_primitiveIdems
  minSpec := minSpecOfAtoms
  mem_minSpec := @mem_minSpecOfAtoms
  maximalOver := maximalOfIdems
  maximalOver_spec _ _ _ _ _ _ hp := ⟨nodup_maximalOfIdems, fun _ => mem_maximalOfIdems hp⟩
  nearBound := logBoundsNear
  nearBound_spec _ := abs_logBoundsNear_sub_lt
  coprimeBase := refinedBase
  coprimeBase_spec pos := have h := isCoprimeBase_refinedBase pos; ⟨h.one_lt, h.coprime, h.eq_prod⟩
  graded := gradedOrder
  graded_spec := gradedOrder_spec
  factor := partFactor
  factor_spec := partFactor_is
  input := readInput
  input_spec := is_readInput
  basisQ_input := basisQ_readInput
  input_gram := readInput_gram

instance : Routines.Fast where
  represent hb hX hx fg := by
    exact poly_reduceIn (poly_one_of_two (poly_one_of_frac hX) hx.ring_one_of).ring_zero hb.enum_of_fun.un hb hX hx fg
  divide hX he hy fg := by
    have h1 := poly_one_of_two (poly_one_of_frac hX) he.ring_one_of
    exact poly_divMod .self h1 h1.ring_zero hX he hy fg
  divide_lt y _ _ pos mem i := have h := repr_divMod_mem_Ico y pos mem i; (abs_of_nonneg h.1).trans_lt h.2
  prodPow := poly_prodPowMod
  prodPow_lt l _ pos mem i := have h := repr_prodPowMod_mem_Ico l pos mem i; (abs_of_nonneg h.1).trans_lt h.2
  generator h𝔞 hX sub fg finite := poly_findGenerator h𝔞 finite (.self (poly_one_of_ideal h𝔞).weaken) hX fg sub
  generator_eq := findGenerator_reduced
  unity := poly_unityGens
  idempotents := poly_primitiveIdems
  minSpec := poly_minSpecOfAtoms
  maximalOver := poly_maximalOfIdems
  nearBound hl hm h := polyU_logBoundsNear hl hm fun i d hd => (h i d hd).2
  coprimeBase := poly_refinedBase
  graded_one h1 hn hr hJ hw hν hb one valid := poly_gradedOrder_one hJ valid h1 hn hr hw hν hb one
  graded_coeff hJ hβ valid := poly_gradedOrder_coeff hJ valid hβ
  factor_maps h1 he _ := poly_partFactor_maps h1 he
  bd_proj h1 he hx _ := bd_partFactor_proj h1 he hx
  input_basis hx hU := poly_readInput hx hU
  input_change hx hU := poly_readInput_change hx hU
  input_generator := poly_findGenerator_input

end QL.LS

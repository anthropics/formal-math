/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.AppendixC
import QL.Named.PartThree
import QL.Named.PartThreeInner

/-! # Paper 1, Definition D.2: the polynomial-time algorithms of the list, of named programs -/

namespace QL.AppC

open Machine

/-- DEFINITION D.2: the programs for the three items of the list, in their order, and their bounds for the time on the
trusted machine. The bounds of Lemmas C.8 and D.1 are polynomial in `X`. The LLL algorithm is a loop of the texts
(`lllText`), whose rounds are counted. -/
theorem elementary_named :
    Arithmetic (fun i => (calculators.1 i).plain) calculators.2 ∧
    (Sublattices restricter.1.plain restricter.2 ∧ PseudoBases splitter.1.plain splitter.2 ∧
      ZBases encoder.1.plain encoder.2 ∧
      Definiteness signTesters.1.plain signTesters.2.2.2 signTesters.2.1.plain signTesters.2.2.1.plain ∧
      Eigenvalues eigenBounder.1.plain eigenBounder.2 ∧
      Degrees degreeTesters.1.plain degreeTesters.2.2.2 degreeTesters.2.1.plain degreeTesters.2.2.1.plain ∧
      Integrality dualizers.1.plain dualizers.2.2.2.2 dualizers.2.1.plain dualizers.2.2.1.plain
        dualizers.2.2.2.1.plain ∧
      WeylLattices weylWriter.1.det weylWriter.2) ∧
    Part3.Approximations (fun i => (Part3.approximators.1 i).plain) Part3.approximators.2 ∧
    LemNormal formNormalizer.1.plain formNormalizer.2 ∧ Maps.ComputedBy Maps.program.1.det Maps.program.2 :=
  ⟨arithmetic_named, ⟨sublattices_named, pseudoBases_named, zBases_named, definiteness_named, eigenvalues_named,
    degrees_named, integrality_named, weylLattices_named⟩, Part3.approximations_named, normal_named,
    Maps.computedBy_named⟩

/-- The programs of the list that run in time polynomial in the length of the input, each with its exponent. -/
def listed : List (Crypto.Prog Empty Empty × ℕ) :=
  (List.ofFn fun i => ((calculators.1 i).plain, calculators.2)) ++
  ((List.ofFn fun i => ((Part3.approximators.1 i).plain, Part3.approximators.2)) ++
  [(restricter.1.plain, restricter.2), (splitter.1.plain, splitter.2), (encoder.1.plain, encoder.2),
    (signTesters.1.plain, signTesters.2.2.2), (signTesters.2.1.plain, signTesters.2.2.2),
    (signTesters.2.2.1.plain, signTesters.2.2.2), (eigenBounder.1.plain, eigenBounder.2),
    (degreeTesters.1.plain, degreeTesters.2.2.2), (degreeTesters.2.1.plain, degreeTesters.2.2.2),
    (degreeTesters.2.2.1.plain, degreeTesters.2.2.2), (dualizers.1.plain, dualizers.2.2.2.2),
    (dualizers.2.1.plain, dualizers.2.2.2.2), (dualizers.2.2.1.plain, dualizers.2.2.2.2),
    (dualizers.2.2.2.1.plain, dualizers.2.2.2.2), (formNormalizer.1.plain, formNormalizer.2)])

/-- Each program of the list runs in time `b^c` for its exponent `c`. -/
private def Timed (l : List (Crypto.Prog Empty Empty × ℕ)) : Prop := ∀ p ∈ l, PolyTime p.1 p.2

private theorem Timed.cons {P c l} (head : PolyTime P c) (tail : Timed l) : Timed ((P, c) :: l) :=
  List.forall_mem_cons.2 ⟨head, tail⟩

private theorem Timed.family {n c l} {P : Fin n → _} (head : ∀ i, PolyTime (P i) c) (tail : Timed l) :
    Timed ((List.ofFn fun i => (P i, c)) ++ l) := List.forall_mem_append.2 ⟨List.forall_mem_ofFn_iff.2 head, tail⟩

private theorem Timed.sum {l} (h : Timed l) : ∀ p ∈ l, PolyTime p.1 (l.map (·.2)).sum := fun p mem =>
  (h p mem).mono (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem))

/-- The sentence after DEFINITION D.2: with ONE exponent `C`, each of these programs takes at most `b^C` steps on an
input of `b = 64 κ` bits, and so writes at most as many words. For Lemmas C.8 and D.1 the bounds are those in
`elementary_named`. -/
theorem elementarySteps_named : ∀ p ∈ listed, PolyTime p.1 (listed.map (·.2)).sum := by
  obtain ⟨numbers, appendix, near, ⟨_, normal, -⟩, -⟩ := elementary_named
  obtain ⟨sub, ⟨_, split, -⟩, ⟨⟨_, encode, -⟩, -⟩, signs, eigen, degrees, duals, -⟩ := appendix
  obtain ⟨_, degree, -⟩ := degrees.numbers
  obtain ⟨_, generators, -⟩ := duals.generators
  refine Timed.sum ?_
  rw [listed]
  exact .family numbers.time <| .family near.time <| .cons sub.1.1 <| .cons split.1.1 <| .cons encode.1.1 <|
    .cons signs.definite.1.1 <| .cons signs.semidefinite.1.1 <| .cons signs.le.1.1 <| .cons eigen.1.1.1 <|
    .cons degree.1.1 <| .cons degrees.slope.1.1 <| .cons degrees.sums.1.1 <| .cons duals.functional.1.1 <|
    .cons duals.form.1.1 <| .cons generators.1.1 <| .cons duals.dual.1.1.1 <| .cons normal.1.1 nofun

end QL.AppC

#named

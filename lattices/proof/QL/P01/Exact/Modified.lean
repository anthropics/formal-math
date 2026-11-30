/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Modified
public import QL.P01.Exact.Find
public import QL.Host.Stacks.Plain
import QL.P01.Exact.FindPoly
import QL.P01.Data.Check.Text
import QL.Close.Short.FP

/-! # The lattices `U_S` (Construction 24.6 (a)), in trusted words -/

public section

namespace QL.Part3

open Echelon Machine

/-- PAPER. Construction 24.6 (a), first sentence: `x_i` is an element of the given `ℤ`-basis of `𝔞_i` outside `𝔭𝔞_i`,
and the images of the `x_i e_i` form a basis of `U/𝔭U`. The proofs read this as `isResidueBasis`. -/
theorem residueVec_basis {k δ : ℕ} (U : LatData (EN k) (Fin δ)) :
    (∀ i, residueGen (U.ideal i) ∈ Set.range (idealBasis (U.ideal i)) ∧
      residueGen (U.ideal i) ∉ prime2 k • (U.ideal i : Submodule (ON k) (EN k))) ∧
    ∃ (mem : ∀ i, U.residueVec i ∈ U.lat.carrierModule)
      (b : Module.Basis (Fin δ) (ON k ⧸ prime2 k) (U.lat.Residue (prime2 k))),
      ∀ i, b i = Submodule.Quotient.mk ⟨_, mem i⟩ :=
  ⟨fun i => residueGen_spec (U.ne i), U.isResidueBasis.mem,
    .mk U.isResidueBasis.linearIndependent U.isResidueBasis.span_eq.ge, Module.Basis.mk_apply _ _⟩

/-- PAPER. Construction 24.6 (a), second sentence: the list `after 0` of bases in reduced row echelon form is in the
lexicographic order and names each subspace `0 ≠ S ⊊ U/𝔭U` once; the member that follows `A` is the first one of
`after A`. -/
theorem after_lists {k δ : ℕ} (U : LatData (EN k) (Fin δ)) :
    (after (0 : Mat δ)).Pairwise (key · < key ·) ∧
      (∀ S, S ≠ ⊥ ∧ S ≠ ⊤ ↔ ∃! A, A ∈ after 0 ∧ rowImage U A = S) ∧
      ∀ A B : Mat δ, (after A).head? = some B → after A = B :: after B := by
  refine ⟨pairwise_after 0, fun S => ?_, fun _ _ => after_of_head?⟩
  rw [← U.isResidueBasis.exists_mem_proper_iff card_quotient_prime2]
  refine ⟨fun ⟨A, listed, e⟩ => ⟨A, ⟨listed, e⟩, fun B hB => ?_⟩, fun h => h.exists⟩
  exact (U.isResidueBasis.existsUnique_rowSubspace card_quotient_prime2 S).unique ⟨(mem_proper.1 hB.1).1, hB.2⟩
    ⟨(mem_proper.1 listed).1, e⟩

private theorem isEncoding {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (A : Mat δ) :
    IsEncoding (U.modifLat A) (U.modif A) (U.frame A) :=
  have pulled : (U.modif A).lat = _ := (U.modifLat A).lat_encoded U.over
  ⟨HermitianLattice.isUnit_basisMat .., fun _ => by rw [pulled]; rfl,
    fun v x y => (congrArg (·.metric.bilinearAt v x y) pulled).trans
      (Metric.bilinearAt_pullBack _ _ (Matrix.mulVec_injective_iff_isUnit.2 (HermitianLattice.isUnit_basisMat ..)) ..)⟩

/-- A lattice of positive rank and a matrix over `𝔽₂`. -/
private structure Input : Type where
  k : ℕ
  δ : ℕ
  U : LatData (EN k) (Fin δ)
  A : Mat δ
  pos : 0 < δ

/-- Text after Construction 24.6, for one program of the trusted machine. -/
theorem exists_modifier : ∃ᵈ (s : Source) (C : ℕ), Modifies s.plain C := by
  have h := Poly.given (x := fun x : Input => (x.U, x.A))
  have degree := h.fst.lat_degree Input.pos
  have rank := (LatData.poly_T h.fst).enum_of_matrix
  obtain ⟨s, C, program⟩ := Feas.exists_fp (t := fun x : Input => x.U.residueText.bind (x.U.modifText · x.A))
    (f := fun x => (x.U.modif x.A, x.U.frame x.A))
    ((Feas.residueText degree rank h.fst).plain_bind (fun _ => LatData.plain_residueText ..) fun residues =>
      .modifText degree.weaken rank.weaken h.fst.weaken residues h.snd.weaken)
    fun x => x.U.plain_residueText.sure_bind fun _ => ((x.U.plain_modifText x.A).out ..).1
  obtain ⟨computes, runs⟩ := program C le_rfl
  exact ⟨s, C, computes.1, fun k δ U A pos =>
    ⟨runs ⟨k, δ, U, A, pos⟩, _, _, computes.2 ⟨k, δ, U, A, pos⟩, isEncoding U A⟩⟩

end QL.Part3

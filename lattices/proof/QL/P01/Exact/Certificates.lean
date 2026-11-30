/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Certificates
public import QL.P01.Exact.VerifierPoly
public import QL.P01.Approx.Output
import QL.Close.Short.FP
import QL.P01.Data.Input.Input
import QL.P01.Data.Invariants
public import QL.Host.Stacks.Plain

/-! # Proposition 24.1 on the machine -/

public section

namespace QL.Part3

open Machine Matrix

variable {k δ : ℕ} {U : LatData (EN k) (Fin δ)} {c : Claim (EN k) δ}

/-- Definition C.7: the data `U.weyl ν` are the encoding of `L_ν(U)`. -/
theorem encodesWeyl (U : LatData (EN k) (Fin δ)) (ν : Shape δ) : EncodesWeyl U ν := by
  refine ⟨_, isWeyl ν U.lat, U.lat_weyl ν ▸ le_antisymm (fun _ ⟨_, hx, e⟩ => e ▸ hx) fun x hx => ?_, fun v => ?_⟩
  · have coords := yMat_mulVec_coord hx.2
    exact ⟨_, (coords.symm ▸ hx : _ *ᵥ _ ∈ (weylLattice ν U.lat).carrierModule), coords⟩
  · rw [U.lat_weyl, weylFull, HermitianLattice.pull, Metric.gram_pullBack_real]

/-- The inputs of the verifier. -/
private structure Input : Type where
  k : ℕ
  δ : ℕ
  U : LatData (EN k) (Fin δ)
  η : ℚ
  w : BinaryTree
  two_le : 2 ≤ δ
  error : 0 < η ∧ η ≤ 1

open Classical in
/-- One program executes the verifier. -/
private theorem exists_program : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    FPBy s.plain C (fun x : Input => (x.U, x.η, x.w))
      (fun x => (Function.partialInv enc x.w).filter fun c : Claim (EN x.k) x.δ => c.Accepted x.U x.η) ∧
    ∀ x : Input, MapsBy s.plain C (x.U, x.η, x.w) (x.U.verifier x.η x.w) :=
  have h := Poly.given (x := fun x : Input => (x.U, x.η, x.w))
  have degree := h.fst.lat_degree fun x => two_pos.trans_le x.two_le
  have rank := (LatData.poly_T h.fst).enum_of_matrix
  Feas.exists_fp (.verifier degree rank Input.two_le h.snd.snd h.fst h.snd.fst Input.error) fun x =>
      (x.U.verifier_sure x.η x.w).mono fun _ ho => Option.ext fun c => by rw [ho, Claim.read_eq_some]

/-- Proof of Proposition 24.1 (b): a term of the canonical filtration, written as in Definition C.2. -/
private theorem exists_basis_le : ∃ᵈ C : ℕ, ∀ k δ (U : LatData (EN k) (Fin δ)) (S : Submodule (EN k) (Fin δ → EN k)),
    2 ≤ δ → U.lat.IsTerm (U.lat.saturatedCut S) → leafCount (U.basisOf S) ≤ leafCount U ^ C := by
  let Γ : Ctx := ⟨{x : Σ k δ, LatData (EN k) (Fin δ) // 2 ≤ x.2.1}, fun x => enc x.1.2.2, fun x => leafCount x.1.2.2⟩
  have hU : Poly Γ fun x => x.1.2.2 := ⟨.inp, .sz⟩
  have hk := hU.lat_degree fun x => two_pos.trans_le x.2
  have hι := (LatData.poly_T hU).enum_of_matrix
  obtain ⟨K, hK, le⟩ := (Small.term_span hk hι hU).image (f := fun x : Γ.ι => x.1.2.2.basisOf)
    (.data_basisOf hk.weaken hι.weaken hU.weaken .var)
  obtain ⟨C, hC⟩ := hK.exists_le_pow fun x =>
    show 1 + 1 ≤ leafCount x.1.2.2.ideal + leafCount x.1.2.2.T from
      add_le_add (BinaryTree.size_pos _) (BinaryTree.size_pos _)
  exact ⟨C, fun k δ U S two term => (le ⟨⟨k, δ, U⟩, two⟩ _ ⟨S, term, rfl⟩).trans (hC _)⟩

/-- Proof of Proposition 24.1, for one program of the trusted machine (named in `verification_named`). -/
theorem exists_verification : ∃ᵈ (s : Source) (C : ℕ), Verification s.plain C := by
  classical
  obtain ⟨s, a, program⟩ := exists_program
  obtain ⟨b, sizes⟩ := verifier_size
  obtain ⟨c, bases⟩ := exists_basis_le
  obtain ⟨computes, runs⟩ := program (max a (max b c)) (le_max_left ..)
  have positive {k δ} (U : LatData (EN k) (Fin δ)) : 0 < leafCount U := BinaryTree.size_pos _
  refine ⟨s, max a (max b c), computes.1, fun k δ U η w two pos le => ⟨runs ⟨k, δ, U, η, w, two, pos, le⟩, _,
    computes.2 ⟨k, δ, U, η, w, two, pos, le⟩, fun c e => ?_, fun c e indep exponent h => ?_⟩,
    fun k δ U η c two _ _ h => ?_, fun k δ U S two step => ?_⟩
  · obtain ⟨spelt, accepted⟩ := Claim.read_eq_some.1 e
    exact ⟨spelt, certifies_iff.2 (accepted.certificate pos le two)⟩
  · exact Claim.read_eq_some.2 ⟨e, Claim.accepted_of_certificate pos le (certifies_iff.1 h) exponent indep⟩
  · exact (sizes k δ U two _ _ _ _ (certifies_iff.1 h)).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by positivity) (positive U)) (by omega))
  · exact (bases k δ U S two (isStep_iff.1 step)).trans (Nat.pow_le_pow_right (positive U) (by omega))

end QL.Part3

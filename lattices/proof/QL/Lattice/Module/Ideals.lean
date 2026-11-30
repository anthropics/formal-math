/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Module.Basic
public import QL.Algebra.Negacyclic.Embed
public import QL.NumberField.Cyclo.Integers
import QL.Lattice.Euclid.Integer.Points

/-! # Ideals of `R` and submodules of finite index of `R^ι` are module lattices (P01 Section 12, first lines); their
determinants. -/

public section

namespace QL

open Euclid Ideal Module

variable {ι : Type} {n : ℕ} [NeZero n]

theorem mem_idealLat {𝔞 : Ideal (Negacyclic ℤ n)} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ idealLat 𝔞 ↔ ∃ x ∈ 𝔞, embed x = y :=
  Iff.rfl

theorem mem_modLat {w : ι → ℝ} {M : Submodule (Negacyclic ℤ n) (ι → Negacyclic ℤ n)}
    {y : EuclideanSpace ℝ (ι × Fin n)} :
    y ∈ modLat w M ↔ ∃ z ∈ M, embedVec w z = y := Iff.rfl

theorem embed_mem_idealLat {𝔞 : Ideal (Negacyclic ℤ n)} {x : Negacyclic ℤ n} : embed x ∈ idealLat 𝔞 ↔ x ∈ 𝔞 :=
  ⟨fun ⟨_, h, e⟩ => embed_injective e ▸ h, fun h => ⟨x, h, rfl⟩⟩

theorem embedVec_mem_modLat {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) {M : Submodule (Negacyclic ℤ n) (ι → Negacyclic ℤ n)}
    {z : ι → Negacyclic ℤ n} : embedVec w z ∈ modLat w M ↔ z ∈ M :=
  ⟨fun ⟨_, h, e⟩ => embedVec_injective hw e ▸ h, fun h => ⟨z, h, rfl⟩⟩

theorem idealLat_top : idealLat (⊤ : Ideal (Negacyclic ℤ n)) = Euclid.integerLattice (Fin n) := by
  ext x
  refine ⟨by rintro ⟨y, -, rfl⟩ j; exact ⟨_, rfl⟩, fun h => ?_⟩
  choose z hz using h
  exact ⟨.ofCoefficients z, trivial, by ext j; simp [hz]⟩

variable [Fintype ι]

private theorem embed_basis : (fun j => embed (Negacyclic.basis ℤ n j)) = EuclideanSpace.basisFun (Fin n) ℝ := by
  funext j
  rw [Negacyclic.basis_apply, embed_zeta_pow, EuclideanSpace.basisFun_apply]

private theorem indep_basis : LinearIndependent ℝ fun j => embed (Negacyclic.basis ℤ n j) := by
  rw [embed_basis]
  exact (EuclideanSpace.basisFun _ ℝ).orthonormal.linearIndependent

/-- The basis `ζʲ eᵢ` of `R^ι`. -/
private noncomputable def vecBasis : Basis (ι × Fin n) ℤ (ι → Negacyclic ℤ n) :=
  (Pi.basis fun _ => Negacyclic.basis ℤ n).reindex (Equiv.sigmaEquivProd ι (Fin n))

private theorem embedVec_vecBasis [DecidableEq ι] (w : ι → ℝ) (p : ι × Fin n) :
    embedVec w (vecBasis p) = EuclideanSpace.single p (w p.1) := by
  ext ⟨i, j⟩
  by_cases h : i = p.1
  · subst h
    simp [vecBasis, Negacyclic.basis_apply, Negacyclic.coefficients_zeta_pow, Pi.single_apply, Prod.ext_iff]
  · simp [vecBasis, h, Prod.ext_iff]

private theorem orthogonal_vecBasis (w : ι → ℝ) :
    Pairwise fun p p' : ι × Fin n => inner ℝ (embedVec w (vecBasis p)) (embedVec w (vecBasis p')) = 0 := by
  classical exact fun p p' ne => by simp [embedVec_vecBasis, EuclideanSpace.inner_single_left, ne]

private theorem indep_vecBasis {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    LinearIndependent ℝ fun p : ι × Fin n => embedVec w (vecBasis p) := by
  classical
  exact linearIndependent_of_ne_zero_of_inner_eq_zero (fun p => by simp [embedVec_vecBasis, hw]) (orthogonal_vecBasis w)

theorem isLat_idealLat (𝔞 : Ideal (Negacyclic ℤ n)) : IsDiscreteLattice (idealLat 𝔞) :=
  isLat_map (Negacyclic.basis ℤ n) indep_basis _

theorem isLat_modLat {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) (M : Submodule (Negacyclic ℤ n) (ι → Negacyclic ℤ n)) :
    IsDiscreteLattice (modLat w M) :=
  isLat_map (φ := embedVec w) vecBasis (indep_vecBasis hw) _

theorem covol_modLat {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) {M : Submodule (Negacyclic ℤ n) (ι → Negacyclic ℤ n)}
    (hM : M.toAddSubgroup.index ≠ 0) : covolume (modLat w M) = M.toAddSubgroup.index * (∏ i, |w i|) ^ n := by
  classical
  refine (covol_map (φ := embedVec w) vecBasis (indep_vecBasis hw) (N := M.restrictScalars ℤ) hM).trans (congrArg _ ?_)
  rw [spannedLattice, covol_span_of_orthogonal (orthogonal_vecBasis w) (indep_vecBasis hw).ne_zero]
  simp [embedVec_vecBasis, Fintype.prod_prod_type, Finset.prod_pow]

variable {a : ℕ}

theorem isModLat_idealLat {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} (h : 𝔞 ≠ ⊥) :
    IsModLat (2 ^ a) 1 (idealLat 𝔞) (zetaIso (2 ^ a)) where
  pow_two := ⟨a, rfl⟩
  isLat := isLat_idealLat 𝔞
  rk_eq := (rk_map (Negacyclic.basis ℤ _) indep_basis (N := 𝔞.restrictScalars ℤ)
    (absNorm_eq_zero_iff.not.2 h)).trans (by simp)
  act_eq := act_eq_of_pow (by positivity) (by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, 𝔞.mul_mem_left _ hz, embed_zeta_mul z⟩) fun x _ => zetaIso_pow_card x
  pow_apply x _ := zetaIso_pow_card x

theorem covol_idealLat {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} (h : 𝔞 ≠ ⊥) : covolume (idealLat 𝔞) = absNorm 𝔞 := by
  refine (covol_map (Negacyclic.basis ℤ _) indep_basis (N := 𝔞.restrictScalars ℤ)
    (absNorm_eq_zero_iff.not.2 h)).trans ?_
  rw [embed_basis, spannedLattice, covol_orthonormal, mul_one]
  rfl

theorem isModLat_modLat {w : ι → ℝ} (hw : ∀ i, w i ≠ 0)
    {M : Submodule (Negacyclic ℤ (2 ^ a)) (ι → Negacyclic ℤ (2 ^ a))} (hM : M.toAddSubgroup.index ≠ 0) :
    IsModLat (2 ^ a) (Fintype.card ι) (modLat w M) (zetaVec ι (2 ^ a)) where
  pow_two := ⟨a, rfl⟩
  isLat := isLat_modLat hw M
  rk_eq := (rk_map (φ := embedVec w) vecBasis (indep_vecBasis hw) (N := M.restrictScalars ℤ) hM).trans (by simp)
  act_eq := act_eq_of_pow (by positivity) (by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, M.smul_mem _ hz, embedVec_zeta_smul w z⟩) fun x _ => zetaVec_pow_card x
  pow_apply x _ := zetaVec_pow_card x

/-- P01, beginning of Section 12: the subgroups of finite index of `R^k` that are invariant under `ζ` are module
lattices of ring degree `n` and rank `k`. -/
theorem isModLat_of_invariant {k : ℕ} {M : AddSubgroup (Fin k → Negacyclic ℤ (2 ^ a))} (hM : M.FiniteIndex)
    (hζ : ∀ z ∈ M, zeta ℤ (2 ^ a) • z ∈ M) :
    IsModLat (2 ^ a) k (M.toIntSubmodule.map (embedVec 1)) (zetaVec (Fin k) (2 ^ a)) := by
  let N : Submodule (Negacyclic ℤ (2 ^ a)) (Fin k → Negacyclic ℤ (2 ^ a)) :=
    { M with smul_mem' c _ := Negacyclic.smul_mem_of_zeta (L := M.toIntSubmodule) hζ c }
  have := isModLat_modLat (w := 1) (fun _ => one_ne_zero) (M := N) hM.index_ne_zero
  rwa [Fintype.card_fin] at this

end QL

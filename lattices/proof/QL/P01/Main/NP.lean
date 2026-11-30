/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Trusted.Filtration
public import QL.P01.ExactNP

/-! # Corollary 24.9 on the trusted machine -/

public section

namespace QL

open Machine ModuleLattices

namespace ModuleLattices

private theorem hasRank (Λ : ModuleLattice) {k₀ : ℕ} (h : Λ.k ≤ k₀) :
    ModGram.HasRank (· ≤ k₀) ⟨Λ.r, Λ.G, Λ.Z⟩ := ⟨Λ.n, Λ.k, Λ.query_k ▸ Λ.valid, Λ.one_le, h⟩

/-- Semistability depends on the Gram matrix only. -/
private theorem semistable_iff (Λ : ModuleLattice) :
    Euclid.Semistable (spannedLattice Λ.b) ↔ Euclid.Semistable (latOf (vecsOf Λ.G) ⊤) := by
  rw [← (isGram_vecsOf Λ.isGram.posDef).semistable_iff, Λ.isGram.semistable_iff, lat_eq_latOf]

private theorem ndj_le_iff (Λ : ModuleLattice) {j : ℕ} {L : ℚ} (h₁ : 1 ≤ j) (h₂ : j ≤ Λ.r) (hL : 0 < L) :
    successiveNormalizedDet (spannedLattice Λ.b) j ≤ √L ↔ successiveNormalizedDet (latOf (vecsOf Λ.G) ⊤) j ≤ √L := by
  rw [← (isGram_vecsOf Λ.isGram.posDef).quotLe_iff h₁ h₂ hL, Λ.isGram.quotLe_iff h₁ h₂ hL, lat_eq_latOf]

theorem semistables_eq (k₀ : ℕ) :
    Semistables k₀ = fun s => ∃ p : ModGram, (p.HasRank (· ≤ k₀) ∧ Euclid.Semistable p.2.lat) ∧ s = bitsOf p := by
  ext s
  constructor
  · rintro ⟨Λ, rank_le, semistable, rfl⟩
    exact ⟨⟨Λ.r, Λ.G, Λ.Z⟩, ⟨hasRank Λ rank_le, (semistable_iff Λ).1 semistable⟩, rfl⟩
  · rintro ⟨p, ⟨⟨n, k, valid, pos, rank_le⟩, semistable⟩, rfl⟩
    let Λ : ModuleLattice := .ofValid valid pos
    exact ⟨Λ, rank_le, (semistable_iff Λ).2 semistable, rfl⟩

theorem triples_eq (k₀ : ℕ) :
    Triples k₀ = fun s => ∃ p, (TripleLe k₀ p ∧ successiveNormalizedDet p.1.2.lat p.2.1 ≤ √p.2.2) ∧ s = bitsOf p := by
  ext s
  constructor
  · rintro ⟨Λ, j, L, rank_le, h₁, h₂, hL, le, rfl⟩
    exact ⟨(⟨Λ.r, Λ.G, Λ.Z⟩, j, L), ⟨⟨hasRank Λ rank_le, h₁, h₂, hL⟩, (ndj_le_iff Λ h₁ h₂ hL).1 le⟩, rfl⟩
  · rintro ⟨⟨p, j, L⟩, ⟨⟨⟨n, k, valid, pos, rank_le⟩, h₁, h₂, hL⟩, le⟩, rfl⟩
    let Λ : ModuleLattice := .ofValid valid pos
    exact ⟨Λ, j, L, rank_le, h₁, h₂, hL, (ndj_le_iff Λ h₁ h₂ hL).2 le, rfl⟩

/-- The ring degree that is read off `ζ` is that of `Λ`. -/
private theorem judged (Λ : ModuleLattice) {V V' C s} {D : Λ.query.Chain → Alg noInterface Bool}
    (h : ∀ Y π, MapsBy V C (s, bitsOf (Y, π)) ((Given.query ⟨Λ.G, Λ.Z⟩).judge D true Y π) ∧
      MapsBy V' C (s, bitsOf (Y, π)) ((Given.query ⟨Λ.G, Λ.Z⟩).judge D false Y π)) : Λ.Judged V V' C s D := by
  have degree : (Given.query ⟨Λ.G, Λ.Z⟩).n = Λ.n :=
    congrArg (·.n) (Given.Valid.query_eq (Λ.query_k ▸ Λ.valid) Λ.one_le)
  unfold Given.query at h degree
  generalize Given.ringDegree _ = n at h degree
  subst degree
  exact h

/-- Proof of Corollary 24.9, semistability (named in `npconp_named`). The hypothesis `k₀ ≥ 1` is not needed. -/
theorem exists_semistables (k₀ : ℕ) :
    ∃ᵈ (V : Source) (V' : Source) (C : ℕ), SemistablesInBoth V.plain V'.plain C k₀ := by
  obtain ⟨V, V', C, both, executes⟩ := decides_semistable k₀
  exact ⟨V, V', C, semistables_eq k₀ ▸ both, fun Λ rank_le =>
    judged Λ (executes ⟨Λ.r, Λ.G, Λ.Z⟩ (hasRank Λ rank_le))⟩

/-- Proof of Corollary 24.9, the triples with `nd_j Λ ≤ λ`. -/
theorem exists_triples (k₀ : ℕ) : ∃ᵈ (V : Source) (V' : Source) (C : ℕ), TriplesInBoth V.plain V'.plain C k₀ := by
  obtain ⟨V, V', C, both, executes⟩ := decides_ndj k₀
  exact ⟨V, V', C, triples_eq k₀ ▸ both, fun Λ j L rank_le one_le le pos =>
    judged Λ (executes (⟨Λ.r, Λ.G, Λ.Z⟩, j, L) ⟨hasRank Λ rank_le, one_le, le, pos⟩)⟩

/-- PAPER. Text after Corollary 24.9: with `Y₁` as a witness, the module lattices of all ranks that are not semistable
form a language in NP. -/
theorem notSemistable_inNP :
    (Promise.ofLanguage fun s => ∃ Λ : ModuleLattice, ¬Euclid.Semistable (spannedLattice Λ.b) ∧
      s = bitsOf Λ.data).InNP := by
  obtain ⟨V, C, c, verifies, -⟩ := isVerifier_denser
  refine (congrArg Promise.ofLanguage (funext fun s => propext ⟨?_, ?_⟩) ▸ verifies :).inNP
  · rintro ⟨p, ⟨⟨n, k, valid, pos, -⟩, unstable⟩, rfl⟩
    let Λ : ModuleLattice := .ofValid valid pos
    exact ⟨Λ, mt (semistable_iff Λ).1 unstable, rfl⟩
  · rintro ⟨Λ, unstable, rfl⟩
    exact ⟨⟨Λ.r, Λ.G, Λ.Z⟩, ⟨⟨Λ.n, Λ.k, Λ.query_k ▸ Λ.valid, Λ.one_le, trivial⟩, mt (semistable_iff Λ).2 unstable⟩, rfl⟩

end ModuleLattices

end QL

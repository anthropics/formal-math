/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Decode.Trusted
import QL.Lattice.Module.Ideals
import Mathlib.Analysis.Complex.ExponentialBounds
public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Side.NTRU.PseudoBasis
import QL.P01.NTRU.PseudoBasis
import QL.Lattice.Module.Lines
public import QLStatement.Base.Math.ListSpan

/-! # Parts 2 and 3 of paper 1: the canonical filtration is determined, and the inputs exist -/

public section

namespace QL.Consistency

open Euclid ModuleLattices Real

/-! ## The canonical filtration -/

/-- A lattice has exactly one canonical filtration. -/
theorem existsUnique_isCanonicalList {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ F} (h : IsDiscreteLattice L) : ∃! Y, IsCanonicalList L Y := by
  simp [isCanonicalList_iff h]

/-- A module lattice has a chain that `HasFiltration` accepts, and all such chains generate the same sublattices. -/
theorem hasFiltration_unique (Λ : ModuleLattice) : (∃ Y, Λ.HasFiltration Y) ∧ ∀ Y Y', Λ.HasFiltration Y →
    Λ.HasFiltration Y' → Y.map (sublattice Λ.b) = Y'.map (sublattice Λ.b) := by
  refine ⟨⟨(filtrationOf Λ.G).map basisRows, Λ.hasFiltration_iff.2 ?_⟩,
    fun _ _ => (existsUnique_isCanonicalList Λ.isLat).unique⟩
  simp [Function.comp_def, listSpan_basisRows]

/-- The filtration is `0 ⊊ Λ` if and only if `Λ` is semistable. -/
theorem isCanonicalList_pair_iff (Λ : ModuleLattice) :
    IsCanonicalList (spannedLattice Λ.b) [⊥, spannedLattice Λ.b] ↔ Semistable (spannedLattice Λ.b) := by
  rw [← isDestabilizing_self_iff]
  refine ⟨fun h => by simpa using h.2.destabilizing 0 one_pos,
    fun h => ⟨by simp, ⟨rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩,
    fun i hi => ?_⟩⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    exacts [(⊥ : Sat _).2, (⊤ : Sat _).2]
  · obtain rfl : i = 0 := by simpa using hi
    exact Λ.lattice_ne_bot.bot_lt
  · obtain rfl : i = 0 := by simpa using hi
    simpa using h

/-! ## Module lattices -/

/-- The orthogonal sum of the lattices `w_i R` is a module lattice; it has a vector of each norm `w_i`. -/
theorem exists_orthogonalSum (a : ℕ) {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ Λ : ModuleLattice, Λ.n = 2 ^ a ∧ Λ.k = k ∧ covolume (spannedLattice Λ.b) = (∏ i, w i : ℕ) ^ 2 ^ a ∧
      ∀ i, ∃ x ∈ spannedLattice Λ.b, ‖x‖ = w i := by
  have index : (⊤ : Submodule (Negacyclic ℤ (2 ^ a)) (Fin k → Negacyclic ℤ (2 ^ a))).toAddSubgroup.index = 1 := by simp
  have ne (i) : (w i : ℝ) ≠ 0 := mod_cast (hw i).ne'
  have hM := isModLat_modLat ne (index.trans_ne one_ne_zero)
  have rational : IsRational (modLat (n := 2 ^ a) (fun i => (w i : ℝ)) ⊤) := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    exact ⟨∑ p : Fin k × Fin _, w p.1 * (y p.1).coefficients p.2 * (w p.1 * (x p.1).coefficients p.2), by
      simp [PiLp.inner_apply]⟩
  have := hM.isLat
  obtain ⟨q, hq⟩ := Given.exists_realizes hM rational (Module.finBasis ℤ _)
  have valid := hq.valid hM
  rw [Fintype.card_fin] at valid
  refine ⟨.ofValid valid hk, rfl, rfl, ?_, fun i => ?_⟩
  · refine (pow_left_inj₀ (ModuleLattice.isLat _).covol_pos.le (by positivity) two_ne_zero).1 ?_
    rw [lat_eq_latOf, (ModuleLattice.isGram _).covol_top_sq]
    refine hq.covol_top_sq.symm.trans ?_
    rw [hq.lat_eq, covol_modLat ne (index.trans_ne one_ne_zero), index]
    simp
  · let unit : Fin k → Negacyclic ℤ (2 ^ a) := Pi.single i (Negacyclic.zeta ℤ _ ^ (0 : Fin (2 ^ a)).1)
    obtain ⟨z, -, hz⟩ := hq.lat_eq.ge (mem_modLat.2 ⟨unit, trivial, rfl⟩)
    refine ⟨latticePoint _ z, (lat_eq_latOf _).ge ⟨z, trivial, rfl⟩, ?_⟩
    have same : ‖latticePoint (vecsOf q.G) z‖ ^ 2 = ‖embedVec (fun i => (w i : ℝ)) unit‖ ^ 2 := by
      rw [← hz, ← pt_intCast, ← pt_intCast, hq.norm_pt_sq, valid.realizes.norm_pt_sq]
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (same.trans ?_)
    rw [norm_embedVec_sq, Finset.sum_eq_single i (fun j _ hj => by simp [unit, hj]) (by simp)]
    simp only [unit, Pi.single_eq_same, embed_zeta_pow]
    simp

/-- In every ring degree there are module lattices of every rank, semistable ones of rank one, and of rank two some that
are not semistable. -/
theorem exists_moduleLattice (a : ℕ) : (∀ k, 1 ≤ k → ∃ Λ : ModuleLattice, Λ.n = 2 ^ a ∧ Λ.k = k) ∧
    (∃ Λ : ModuleLattice, Λ.n = 2 ^ a ∧ Λ.k = 1 ∧ Semistable (spannedLattice Λ.b)) ∧
    ∃ Λ : ModuleLattice, Λ.n = 2 ^ a ∧ Λ.k = 2 ∧ ¬Semistable (spannedLattice Λ.b) := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · obtain ⟨Λ, hn, hk, -⟩ := exists_orthogonalSum a hk 1 fun _ => one_pos
    exact ⟨Λ, hn, hk⟩
  · obtain ⟨Λ, hn, hk, -⟩ := exists_orthogonalSum a le_rfl 1 fun _ => one_pos
    obtain ⟨ζ, -, hΛ⟩ := Λ.exists_realizes
    exact ⟨Λ, hn, hk, (hk ▸ hΛ).semistable⟩
  · obtain ⟨Λ, hn, hk, covol_eq, short⟩ := exists_orthogonalSum a one_le_two ![1, 4] (by decide)
    obtain ⟨x, hx, norm_eq⟩ := short 0
    have x_ne : x ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_eq])
    have nd_eq : normalizedDet (spannedLattice Λ.b) = 2 := by
      rw [normalizedDet, covol_eq, Λ.rk_lattice, Λ.rank, hn, hk]
      refine (congrArg (· ^ _) ?_).trans (pow_rpow_inv_natCast zero_le_two (by positivity))
      norm_num [pow_mul]
    refine ⟨Λ, hn, hk, fun stable => ?_⟩
    have := (Λ.isLat.semistable_iff_forall Λ.lattice_ne_bot).1 stable (ℤ ∙ x) (by simpa using hx) (by simpa using x_ne)
    rw [nd_eq, nd_span_singleton x_ne, norm_eq] at this
    norm_num at this

/-- The module `R^k` has a pseudo-basis: unit vectors, and the powers of `ζ` as the basis of each ideal. -/
theorem exists_pseudoBasis (a k : ℕ) (hk : 1 ≤ k) : ∃ M : PseudoBasis, M.a = a ∧ M.k = k := by
  refine ⟨⟨a, k, Pi.basisFun _ _, fun _ => Negacyclic.basis ℚ _, hk, (Pi.basisFun ..).linearIndependent,
    fun _ => (Negacyclic.basis ..).linearIndependent, fun _ j => ?_⟩, rfl, rfl⟩
  rw [Negacyclic.eq_sum (_ * _)]
  refine sum_mem fun l _ => ?_
  have power : Negacyclic.zeta ℚ (2 ^ a) ^ (l : ℕ) ∈ Submodule.span ℤ (.range (Negacyclic.basis ℚ (2 ^ a))) :=
    Submodule.subset_span ⟨l, Negacyclic.basis_apply l⟩
  have integral : Negacyclic.zeta ℚ (2 ^ a) * Negacyclic.basis ℚ _ j =
      Negacyclic.toRat (Negacyclic.zeta ℤ _ ^ (j + 1 : ℕ)) := by
    rw [map_pow, Negacyclic.map_zeta, Negacyclic.basis_apply, pow_succ']
  rw [integral, Negacyclic.coefficients_map, eq_intCast, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ power

/-- There are modules that are given by a `ℤ`-basis. -/
theorem nonempty_moduleBasis : Nonempty ModuleBasis :=
  have ⟨M, _⟩ := exists_pseudoBasis 0 1 le_rfl
  ⟨M.toModuleBasis⟩

/-! ## Sampling instances -/

/-- There are sampling instances in every dimension, for both values of `ε`. -/
theorem exists_instance {D : ℕ} (hD : 1 ≤ D) (eighth : Bool) :
    ∃ I : SamplingInstance, I.Valid ∧ I.D = D ∧ I.eighth = eighth := by
  let I : SamplingInstance := ⟨D, 1, (12 * D : ℚ) • 1, 0, eighth⟩
  have pos : (0 : ℝ) < 12 * D := by positivity
  have gram : I.bR = 1 := by simp [I, SamplingInstance.bR]
  have form : I.SR = (12 * D : ℝ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [I, h]
  have inv : I.SR⁻¹ = (12 * D : ℝ)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [form, smul_mul_smul_comm, inv_mul_cancel₀ pos.ne', one_mul, one_smul])
  have trace : (I.SR⁻¹ * I.bR).trace = 1 / 12 := by
    simp [inv, gram, I]
    field_simp
  have log_le (k : ℕ) (h₀ : 0 < k) (hk : k ≤ 4) : (1 / 12 : ℝ) ≤ 1 / (4 * log (2 ^ k)) := by
    have le_four : (k : ℝ) ≤ 4 := mod_cast hk
    rw [log_pow, div_le_div_iff₀ (by norm_num) (by have := log_two_gt_d9; positivity)]
    nlinarith [log_two_lt_d9, log_two_gt_d9]
  refine ⟨I, ⟨gram ▸ .one, form ▸ Matrix.PosDef.one.smul pos, trace ▸ ?_⟩, rfl, rfl⟩
  cases eighth
  · exact (log_le 3 (by omega) (by omega)).trans_eq (by norm_num [I, SamplingInstance.eps])
  · exact (log_le 4 (by omega) le_rfl).trans_eq (by norm_num [I, SamplingInstance.eps])

end QL.Consistency

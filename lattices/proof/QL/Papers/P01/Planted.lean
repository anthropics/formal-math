/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartTwo
public import QLStatement.Base.Lattice.Hull
public import QLStatement.Base.Number.Quotients
public import QLStatement.Base.Model.Quantum
import QL.P01.Decode.Lattice.Kannan
import QL.P01.Lemmas.Below
import QL.P01.Main.Slopes
import QL.Lattice.Smoothing.Slopes
import QL.NumberField.Cyclo.Divisors
public import QLStatement.Base.Lattice.Modules
import QL.Lattice.Filtration.NdMax

/-! # Equation (11.1), Corollary 11.4 (c), Propositions 11.11 and 12.7 in the words of `PaperDefs` and `PaperDetails` -/

public section

namespace QL.P01

open Euclid MLWE

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} [NeZero n] {ζ : F ≃ₗᵢ[ℝ] F} {w : ℝ} {y : F}

private theorem cyc_eq (hy : (ζ ^ n) y = -y) :
    cyc (embZeta n ζ) (embVec w y (ringOne n)) = .span ℤ (Set.range (shifts n ζ w y)) := by
  rw [cyc_eq_span (NeZero.pos n)]
  · simp only [embZeta_pow_embVec, zetaIso_pow_single]
    rfl
  · rw [embZeta_pow_embVec, hy, zetaIso_pow_card]
    simp [embVec, ← WithLp.toLp_neg]

private theorem embeddingLattice_eq {Λ : Submodule ℤ F} (hy : (ζ ^ n) y = -y) :
    embeddingLattice n Λ ζ y w = kannan n Λ ζ y w := by
  rw [embeddingLattice, Submodule.span_union, kannan, cyc_eq hy]
  congr 1
  rw [linearImage, ← Submodule.span_eq (Submodule.map _ Λ), Submodule.map_coe]
  exact congrArg _ (Set.image_congr fun _ _ => rfl)

private theorem coefficientLattice_eq (𝔞 : Ideal (Negacyclic ℤ n)) : coefficientLattice 𝔞 = idealLat 𝔞 :=
  Submodule.span_eq (idealLat 𝔞)

private theorem congruenceLattice_eq {d m q : ℕ} (ω : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    congruenceLattice ω A = latA ω A := Submodule.span_eq (latA ω A)

end

theorem corollary_11_4c : Corollary_11_4c := fun _ _ _ _ _ lattice ne =>
  ⟨fun _ hj => ndj_le_lam lattice hj.1 hj.2, lam_one_le_sqrt_mul_ndj lattice ne, ndj_last_le_smoothing lattice ne⟩

open Euclid in
theorem equation_11_1 : Equation_11_1 := fun _ _ _ _ _ h ne =>
  ⟨h.isGreatest_nd_along ne, h.etaDet_eq_inv, h.minNormalizedDet_le le_rfl ne, h.nd_le_ndMax ne⟩

theorem proposition_11_11 : Proposition_11_11 := fun F _ _ _ a k Λ ζ hk ⟨lat, rank, onto, power⟩ t ht x hx => by
  intro w close Y s chain u
  have module : IsModLat (2 ^ a) k Λ ζ := ⟨⟨a, rfl⟩, lat, rank, SetLike.coe_injective onto, power⟩
  have pos : 0 < w := (norm_nonneg _).trans_lt close
  have shift := module.pow_apply_sp (sub_mem ht (Submodule.subset_span hx))
  rw [embeddingLattice_eq (module.pow_apply_sp ht)] at chain ⊢
  obtain ⟨line, mem⟩ := ModuleLattices.planted module hk ht pos rfl hx close chain
  have ne : embVec w (t - x) (ringOne (2 ^ a)) ≠ 0 := fun zero => by
    simpa [lastCoord_embVec pos.ne'] using congrArg (lastCoord w) zero
  rw [(module.isModLat_kannan ht pos).eq_lineOf line mem ne, lineOf, cyc_eq shift]
  exact and_congr_right' (SetLike.ext_iff.1 (Submodule.span_span_of_tower ..) u)

theorem proposition_12_7 : Proposition_12_7 := fun a d m q ω t₀ η => by
  intro n k lambdaQ hd hm hq one_le rational one_le_t masses large hη
  have mem {𝔞} : 𝔞 ∈ idealDivisors (2 ^ a) q ↔ _ := mem_idealDivisors (by omega)
  have count := Nat.subtype_card (idealDivisors (2 ^ a) q) fun _ => mem
  simp only [coefficientLattice_eq, congruenceLattice_eq, ModuleLWE.idealCountRoot, ModuleLWE.latticeScale, count, n, k,
    lambdaQ, Nat.cast_add] at masses large ⊢
  refine le_trans ?_ (ModuleLattices.randomMatrices a d m q ω t₀ η hd hm hq ⟨one_le, rational⟩
    ⟨one_le_t, fun 𝔞 h => (masses 𝔞 (mem.1 h)).1, fun 𝔞 h => (masses 𝔞 (mem.1 h)).2⟩ large hη)
  have : NeZero q := ⟨by omega⟩
  gcongr
  exact Nat.card_mono (Set.toFinite _) fun A bad good => bad good.2

/-- The hypotheses of Proposition 11.11 hold for `ℤ` with `ζ = -1` and `t = x = 0`. -/
example : ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 1)), IsModuleLattice 0 1 Λ (.neg ℝ) ∧
    ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ < minNormalizedDet Λ / 2 :=
  have ne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by simp
  ⟨ℤ ∙ _, ⟨isLat_span_singleton ne, latticeRank_span_singleton ne, by ext; simp, fun _ _ => by simp⟩,
    by simpa using (isLat_span_singleton ne).minNormalizedDet_pos (by simp)⟩

end QL.P01

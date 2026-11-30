/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Tensor.Exterior
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # The coefficients `shuffle S T W` of `e_S ∧ e_T` -/

public section

namespace QL

open Matrix Set.powersetCard

variable {R : Type*} [CommRing R] {m n δ a b c N : ℕ}

theorem shuffle_ne_zero_iff {S T W : Finset (Fin δ)} : shuffle S T W ≠ 0 ↔ Disjoint S T ∧ S ∪ T = W := by
  rw [shuffle]
  split_ifs with h
  · exact iff_of_true (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun t _ => by
      split_ifs <;> simp) h
  · simp [h]

theorem shuffle_mul_self {S T W : Finset (Fin δ)} (h : Disjoint S T) (hW : S ∪ T = W) :
    shuffle S T W * shuffle S T W = 1 := by
  rw [shuffle, ite_eq_left ⟨h, hW⟩, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun s _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun t _ => by split_ifs <;> simp

theorem shuffle_empty_left (T W : Finset (Fin δ)) : shuffle ∅ T W = if T = W then 1 else 0 := by
  simp [shuffle]

theorem shuffle_empty_right (S W : Finset (Fin δ)) : shuffle S ∅ W = if S = W then 1 else 0 := by
  simp [shuffle]

theorem shuffle_eq_zero_of_ne (h : N ≠ a + b) (S : IndexSubset δ a) (T : IndexSubset δ b) (W : IndexSubset δ N) :
    shuffle S.1 T.1 W.1 = 0 := by
  by_contra h0
  obtain ⟨hd, hW⟩ := shuffle_ne_zero_iff.1 h0
  exact h (by rw [← W.card, ← hW, Finset.card_union_of_disjoint hd, S.card, T.card])

private theorem increasingList_permOfDisjoint {S : IndexSubset δ a} {T : IndexSubset δ b} (h : Disjoint S.1 T.1)
    (x : Fin (a + b)) :
    IndexSubset.increasingList (disjUnion h) (permOfDisjoint h x) = Fin.append S.increasingList T.increasingList x := by
  change ((orderIsoOfFin (disjUnion h)) ((orderIsoOfFin (disjUnion h)).symm _) : Fin δ) = _
  rw [OrderIso.apply_symm_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · rw [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]
    rfl

private theorem sign_permOfDisjoint {S : IndexSubset δ a} {T : IndexSubset δ b} (h : Disjoint S.1 T.1) :
    ((permOfDisjoint h).sign : ℤ) = ∏ s ∈ S.1, ∏ t ∈ T.1, if s < t then 1 else -1 := by
  have hlt (x y : Fin (a + b)) : permOfDisjoint h x < permOfDisjoint h y ↔
      Fin.append S.increasingList T.increasingList x < Fin.append S.increasingList T.increasingList y := by
    rw [← increasingList_permOfDisjoint h, ← increasingList_permOfDisjoint h, OrderEmbedding.lt_iff_lt]
  have inside {k} (U : IndexSubset δ k) (x y : Fin k) :
      (if x < y then if U.increasingList x < U.increasingList y then (1 : ℤˣ) else -1 else 1) = 1 := by
    by_cases lt : x < y <;> simp [lt]
  have across (x : Fin a) (y : Fin b) : Fin.castAdd b x < Fin.natAdd a y := Nat.lt_add_right y.1 x.2
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp_rw [hlt, ← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    (Fin.strictMono_castAdd b).lt_iff_lt, (Fin.strictMono_natAdd a).lt_iff_lt, inside, ite_eq_left (across _ _),
    ite_eq_right (across _ _).le.not_gt]
  simp [S.prod_eq_prod_increasingList, T.prod_eq_prod_increasingList, apply_ite Units.val]

/-- Mathlib's basis `e_S` of the exterior algebra of `R^δ`. -/
private noncomputable abbrev extBasis (R : Type*) [CommRing R] (δ : ℕ) :
    Module.Basis (Finset (Fin δ)) R (ExteriorAlgebra R (Fin δ → R)) := (Pi.basisFun R (Fin δ)).ExteriorAlgebra

private theorem extBasis_mul (S : IndexSubset δ a) (T : IndexSubset δ b) :
    extBasis R δ S.1 * extBasis R δ T.1 =
      ∑ W : IndexSubset δ (a + b), (shuffle S.1 T.1 W.1 : R) • extBasis R δ W.1 := by
  by_cases h : Disjoint S.1 T.1
  · rw [ExteriorAlgebra.basis_mul_of_disjoint _ S T h, Finset.sum_eq_single (disjUnion h)]
    · rw [show shuffle S.1 T.1 (disjUnion h).1 = ((permOfDisjoint h).sign : ℤ) by
          simp [shuffle, h, sign_permOfDisjoint], Int.cast_smul_eq_zsmul, Units.smul_def]
    · intro W _ hW
      rw [shuffle, ite_eq_right fun e => hW (Subtype.ext (by simp [← e.2])), Int.cast_zero, zero_smul]
    · simp
  · rw [ExteriorAlgebra.basis_mul_of_not_disjoint _ S T h]
    simp [shuffle, h]

private theorem map_extBasis (g : Matrix (Fin m) (Fin n) R) (T : IndexSubset n c) :
    ExteriorAlgebra.map (toLin' g) (extBasis R n T.1) = ∑ S : IndexSubset m c, compound c g S T • extBasis R m S.1 := by
  have h := congrArg Subtype.val (((Pi.basisFun R (Fin m)).exteriorPower c).sum_repr
    (exteriorPower.map c (toLin' g) ((Pi.basisFun R (Fin n)).exteriorPower c T)))
  simp only [← LinearMap.toMatrix_apply, toMatrix_exteriorPower_map] at h
  rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family_apply_coe] at h
  rw [ExteriorAlgebra.basis_apply_powersetCard, ExteriorAlgebra.map_apply_ιMulti, ← Function.comp_assoc]
  refine h.symm.trans ?_
  simp [ExteriorAlgebra.basis_eq_coe_basis]

private theorem repr_sum_extBasis (x : IndexSubset δ N → R) (W : IndexSubset δ N) :
    (extBasis R δ).repr (∑ W' : IndexSubset δ N, x W' • extBasis R δ W'.1) W.1 = x W := by
  simp [Finsupp.single_apply, Subtype.val_inj]

/-- The Laplace expansion by complementary minors. -/
theorem sum_shuffle_mul_compound (g : Matrix (Fin m) (Fin n) R) (S' : IndexSubset n a) (T' : IndexSubset n b)
    (W : IndexSubset m N) :
    ∑ S : IndexSubset m a, ∑ T : IndexSubset m b, (shuffle S.1 T.1 W.1 : R) * (compound a g S S' * compound b g T T') =
      ∑ W' : IndexSubset n N, compound N g W W' * (shuffle S'.1 T'.1 W'.1 : R) := by
  by_cases hN : N = a + b
  · subst hN
    have hL : ExteriorAlgebra.map (toLin' g) (extBasis R n S'.1 * extBasis R n T'.1) = ∑ W₁ : IndexSubset m (a + b),
        (∑ W' : IndexSubset n (a + b), compound (a + b) g W₁ W' *
          (shuffle S'.1 T'.1 W'.1 : R)) • extBasis R m W₁.1 := by
      rw [extBasis_mul, map_sum]
      simp_rw [map_smul, map_extBasis, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    have hR : ExteriorAlgebra.map (toLin' g) (extBasis R n S'.1) * ExteriorAlgebra.map (toLin' g) (extBasis R n T'.1) =
        ∑ W₁ : IndexSubset m (a + b), (∑ S : IndexSubset m a, ∑ T : IndexSubset m b,
          (shuffle S.1 T.1 W₁.1 : R) * (compound a g S S' * compound b g T T')) • extBasis R m W₁.1 := by
      rw [map_extBasis, map_extBasis, Finset.sum_mul_sum]
      simp_rw [smul_mul_smul_comm, extBasis_mul, Finset.smul_sum, smul_smul, Finset.sum_smul]
      refine ((Finset.sum_congr rfl fun S _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [mul_comm]
    have h := congrArg (fun x => (extBasis R m).repr x W.1) ((hL.symm.trans (map_mul _ _ _)).trans hR)
    simp only [repr_sum_extBasis] at h
    exact h.symm
  · simp [shuffle_eq_zero_of_ne hN]

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Schmidt.Law
public import QL.Run.Texts.Draw
public import QL.Text.Alg.Loops.Close
import QL.Comb.List.Basic
public import QLStatement.Cited.Text.LWE.BLPRS13Exact
public import QL.Gauss.Form.Basic
import QL.Lattice.Gauss.Law.Basic
public import QL.LinAlg.Euclid.Numbers
public import QL.LinAlg.Gram.Definite
import QL.Num.Interval.Ball
import QL.Comb.List.Split

/-! # Widths and centers of Klein's sampler, for Gram matrices and for vectors

`G` is the Gram matrix of the basis, `t` are the coefficients of `c`; the vector `y = c + ∑ z_i b_i` is held by `z`. -/

public section

namespace QL

open InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- `s_i² = s² / ‖b̃_i‖²` -/
@[expose] noncomputable def Klein.sqOf (b : Fin k → F) (r : ℝ) (i : Fin k) : ℝ :=
  r ^ 2 / ‖gramSchmidt ℝ b i‖ ^ 2

/-- `ĉ_i = -⟨b̃_i, c + ∑_(j > i) z_j b_j⟩ / ‖b̃_i‖²` -/
@[expose] noncomputable def Klein.ctrOf (b : Fin k → F) (y : F) (z : Fin k → ℤ) (i : Fin k) : ℝ :=
  -⟪gramSchmidt ℝ b i, y + ∑ j ∈ .Ioi i, (z j : ℝ) • b j⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2

end QL

namespace QL.Klein

open Draw Real Matrix InnerProductSpace

variable {k : ℕ}

/-- Each integer is kept with a number `c z i` that depends only on the integers drawn before. -/
theorem _root_.QL.Draw.inTurn_centered {K : Fin k → (Fin k → ℤ) → PMF ℤ} {c : (Fin k → ℤ) → Fin k → ℚ}
    (later : ∀ i z z', (∀ j, i < j → z j = z' j) → c z i = c z' i) :
    inTurn (fun i (w : Klein.WithCenters k) => (K i w.ints).map (·, c w.ints i)) (List.finRange k).reverse =
      (inTurn K (List.finRange k).reverse).map fun z i => (z i, c z i) := by
  let kept (u : List (Fin k)) (z : Fin k → ℤ) : Klein.WithCenters k := fun j => (z j, if j ∈ u then c z j else 0)
  refine Eq.trans (congrArg (List.foldlM _ · _) (show 0 = kept [] 0 by simp [kept, Pi.zero_def, Prod.mk_zero_zero]))
    ((PMF.map_foldlM_prefix (f := fun z i => (K i z).map (Function.update z i)) kept fun u i v z e => ?_).symm.trans ?_)
  · have drawn j : j ∈ u ↔ i < j :=
      List.Pairwise.mem_before (r := (· > ·)) (e ▸ List.pairwise_reverse.2 (List.pairwise_lt_finRange k)) (e ▸ by simp)
    have next x : Function.update (kept u z) i (x, c z i) = kept (u ++ [i]) (Function.update z i x) := by
      have center j (le : i ≤ j) : c (Function.update z i x) j = c z j :=
        later _ _ _ fun _ lt => Function.update_of_ne (le.trans_lt lt).ne' ..
      funext j
      rcases eq_or_ne j i with rfl | ne
      · simp [kept, center]
      · simp +contextual [kept, ne, drawn, center, le_of_lt]
    simp only [PMF.map_comp, Function.comp_def, ← next]
    rfl
  · exact congrArg (PMF.map · _) (funext fun z => by simp [kept])

section
variable {K : Type} [Field K]

/-- `ĉ_i = -⟨c + ∑_(j > i) z_j b_j, b̃_i⟩ / ‖b̃_i‖²` -/
@[expose] def ctr (G : Matrix (Fin k) (Fin k) K) (t : Fin k → K) (z : Fin k → ℤ) (i : Fin k) : K :=
  gsCenter G (fun j => t j + z j) i - t i

variable {G : Matrix (Fin k) (Fin k) K} {t : Fin k → K} {sq : K}

theorem ctr_congr {i} {z z' : Fin k → ℤ} (h : ∀ j, i < j → z j = z' j) : ctr G t z i = ctr G t z' i := by
  rw [ctr, ctr, gsCenter_congr fun j lt => by rw [h j lt]]

variable [LinearOrder K] [StarRing K] [TrivialStar K] (hG : G.PosDef)
include hG

/-- `y = ∑ (z_i - ĉ_i) b̃_i` -/
theorem quad_eq_sum_ctr (z : Fin k → ℤ) :
    quad G (fun j => t j + z j) = ∑ i, gsSq G i * (z i - ctr G t z i) ^ 2 := by
  rw [quad_eq_sum_gsSq hG]
  exact Finset.sum_congr rfl fun i _ => by rw [ctr]; ring

theorem splits_ctr (f : K →+* ℝ) (h0 : ∀ i, 0 < f (gsSq G i)) (hs : 0 < f sq) :
    Splits (fun i => √(f (sqAt G sq i))) (fun z i => f (ctr G t z i)) fun z =>
      f (quad G fun j => t j + z j) / f sq := by
  have pos i : 0 < f (sqAt G sq i) := by rw [sqAt, map_div₀]; exact div_pos hs (h0 i)
  refine ⟨fun i => sqrt_pos.2 (pos i), fun i z z' h => congrArg f (ctr_congr h), fun z => ?_⟩
  rw [quad_eq_sum_ctr hG, map_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [sq_sqrt (pos i).le, sqAt]; simp [div_div_eq_mul_div, mul_comm]

end

theorem splits_rat {G : Matrix (Fin k) (Fin k) ℚ} {t : Fin k → ℚ} {sq : ℚ} (hG : G.PosDef) (hs : 0 < sq) :
    Splits (fun i => √(sqAt G sq i : ℚ)) (fun z i => (ctr G t z i : ℚ)) fun z =>
      (quad G fun j => t j + z j : ℚ) / (sq : ℝ) :=
  splits_ctr hG (Rat.castHom ℝ) (fun i => Rat.cast_pos.2 (gsSq_pos hG i)) (Rat.cast_pos.2 hs)

theorem splits_real {G : Matrix (Fin k) (Fin k) ℝ} {t : Fin k → ℝ} {sq : ℝ} (hG : G.PosDef) (hs : 0 < sq) :
    Splits (fun i => √(sqAt G sq i)) (ctr G t) fun z => (quad G fun j => t j + z j) / sq :=
  splits_ctr hG (.id ℝ) (gsSq_pos hG) hs

/-! ## Vectors -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : Fin k → F} {r : ℝ} {y : F}

theorem sqOf_eq_sqAt (i) : sqOf b r i = sqAt (gram ℝ b) (r ^ 2) i := by
  rw [sqOf, sqAt, gsSq_gram]

theorem ctrOf_eq_ctr (hb : LinearIndependent ℝ b) (t : Fin k → ℝ) (z i) :
    ctrOf b (∑ j, t j • b j) z i = ctr (gram ℝ b) t z i := by
  have inner := sum_inner_gramSchmidtVector hb (fun j => t j + ((if i < j then z j else 0 : ℤ) : ℝ)) i
  rw [ctr_congr (z' := fun j => if i < j then z j else 0) fun j l => by simp [l], ctrOf, real_inner_comm,
    div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero i hb))), ctr]
  simp only [add_smul, Finset.sum_add_distrib, Int.cast_ite, Int.cast_zero, ite_smul, zero_smul, ← Finset.sum_filter,
    Finset.filter_lt_eq_Ioi, lt_irrefl, ite_false] at inner ⊢
  linarith

theorem splits_gs (hb : LinearIndependent ℝ b) (hy : y ∈ Submodule.span ℝ (Set.range b)) (hr : 0 < r) :
    Splits (fun i => √(sqOf b r i)) (ctrOf b y) fun z => ‖y + ∑ j, (z j : ℝ) • b j‖ ^ 2 / r ^ 2 := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  convert splits_real (t := t) (posDef_gram_of_linearIndependent hb) (pow_pos hr 2) using 2 with i _ z
  · rw [sqOf_eq_sqAt]
  · exact funext₂ (ctrOf_eq_ctr hb t)
  · simp [quad_gram, add_smul, Finset.sum_add_distrib]

theorem log_le_sqOf (hb : LinearIndependent ℝ b) (hr : 0 < r)
    (h : (⨆ i, ‖gramSchmidt ℝ b i‖) * √(log (2 * k + 4) / π) ≤ r) (i) :
    log (2 * k + 4) / π ≤ sqOf b r i := by
  have n0 : 0 < ‖gramSchmidt ℝ b i‖ := norm_pos_iff.2 (gramSchmidt_ne_zero i hb)
  rw [sqOf, ← sqrt_le_sqrt_iff (by positivity), ← div_pow, sqrt_sq (by positivity), le_div_iff₀' n0]
  exact le_trans (by gcongr; exact le_ciSup (f := fun i => ‖gramSchmidt ℝ b i‖) (Set.finite_range _).bddAbove i) h

/-- The discrete Gaussian on a coset, in coordinates. -/
theorem map_gaussianLaw [FiniteDimensional ℝ F] (hb : LinearIndependent ℝ b) (hr : 0 < r) (y : F) :
    (gaussianLaw fun z : Fin k → ℤ => ‖y + ∑ j, (z j : ℝ) • b j‖ ^ 2 / r ^ 2).map (fun z => y + ∑ j, (z j : ℝ) • b j) =
      cosetLaw (.span ℤ (Set.range b)) r y := by
  simpa only [coordLaw, sub_neg_eq_add, add_comm y, Int.cast_smul_eq_zsmul] using! (isBasis_spannedLattice
    hb).map_coordLaw_add hr y

end QL.Klein

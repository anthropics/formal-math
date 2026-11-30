/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Test.Solvers
public import QL.Algo.Lattice.Data.Size
import QL.P02.Cut.Filtration
public import QLStatement.P02.Objects
public import QL.P02.Background.Basic
public import QL.Algo.Lattice.Basis.ListsPoly
public import QL.P02.Haar.Basic
public import QLStatement.P02.Text.TwoRuns

/-! # Paper 2: lists of vectors as solutions of the problems of the end statements; sizes of solutions -/

public section

namespace QL.P02

open Euclid Submodule Matrix Rand

variable {n : ℕ} {B : QMat n} {v : List (QVec n)}

@[poly] theorem poly_toFn {Γ : Ctx} {n : Γ.ι → ℕ} {v : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hv : Poly Γ v) :
    Poly Γ fun i => toFn (v i) :=
  have zero := poly_zero hn
  hv.let_ (f := fun _ v => toFn v) (by clear hv; poly [toFn])

theorem vecR_toFn (h : v.length = n) (i : Fin n) : toSpace (toFn v i) = fam v (i.cast h.symm) := by
  simp [toFn, fam, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (i.2.trans_eq h.symm)]

theorem toFn_mem (h : v.length = n) (i : Fin n) : toFn v i ∈ v := by
  simp [toFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (i.2.trans_eq h.symm)]

end QL.P02

namespace QL.IsFull

open Euclid P02 Rand

variable {n : ℕ} {B : QMat n} {v : List (QVec n)}

theorem length_eq (hB : Common.HasIndependentColumns B) (h : IsFull (Common.latticeOf B) (fam v)) : v.length = n :=
  h.card.trans (Common.HasIndependentColumns.rk_latP hB)

theorem toFn (hB : Common.HasIndependentColumns B) (h : IsFull (Common.latticeOf B) (fam v)) :
    Common.AreIndependentLatticeVectors B (P02.toFn v) := by
  have len : v.length = n := h.length_eq hB
  refine ⟨fun i => ?_, (indep_cols (B := ofCols v)).1 ?_⟩
  · rw [vecR_toFn len]
    exact h.mem _
  · rw [cols_ofCols len]
    exact h.indep

end QL.IsFull

namespace QL.P02

open Euclid Submodule Matrix Rand

variable {n : ℕ} {B : QMat n} {v : List (QVec n)} {ε γ : ℝ}

theorem spanLe_toFn (h : v.length = n) (r : ℝ) :
    spanOfShort (fun i : Fin n => toSpace (toFn v i)) r = spanOfShort (fam v) r := by
  refine congrArg (span ℝ) (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, (congrArg norm (vecR_toFn h i)).ge.trans hi, (vecR_toFn h i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.cast h, (congrArg norm (vecR_toFn h (i.cast h))).le.trans hi, vecR_toFn h (i.cast h)⟩

theorem spanLe_le_of_mem {u : Fin n → QVec n} (h : ∀ i, u i ∈ v) (r : ℝ) :
    spanOfShort (fun i => toSpace (u i)) r ≤ spanOfShort (fam v) r := by
  refine spanLe_fam .. ▸ span_mono ?_
  rintro _ ⟨i, short, rfl⟩
  exact ⟨u i, ⟨h i, short⟩, rfl⟩

theorem ApproxMinima.sol (hB : Common.HasIndependentColumns B) (h : ApproxMinima (Common.latticeOf B) γ (fam v)) :
    (Common.MinimaFiltration n γ).IsSolution B (toFn v) :=
  ⟨h.toIsFull.toFn hB, fun x hx => spanLe_toFn (h.toIsFull.length_eq hB) _ ▸ h.span_le x hx⟩

theorem approxMinima_of_sol {B : RatMatrix n n} {v} (hB : Common.HasIndependentColumns B)
    (h : (Common.MinimaFiltration n γ).IsSolution B v) :
    ApproxMinima (Common.latticeOf B) γ fun i => toSpace (v i) :=
  ⟨⟨Common.linearIndependent_pt.2 h.1.2, h.1.1, hB.rk_latP.symm⟩, h.2⟩

/-- GUARD. Reading of `Common.MinimaFiltration`: the two forms of P02 Definition 1.2 agree. -/
theorem minima_sol_iff {B : RatMatrix n n} {v} (hB : Common.HasIndependentColumns B) :
    (Common.MinimaFiltration n γ).IsSolution B v ↔ ApproxMinima (Common.latticeOf B) γ fun i => toSpace (v i) :=
  ⟨approxMinima_of_sol hB, fun h => ⟨⟨h.mem, Common.linearIndependent_pt.1 h.indep⟩, h.span_le⟩⟩

/-- GUARD. Reading of `SmoothingFiltration`: the two forms of P02 Definition 3.8 agree. -/
theorem filtered_sol_iff {B : RatMatrix n n} {v} (hB : Common.HasIndependentColumns B) :
    (SmoothingFiltration n ε γ).IsSolution B v ↔ ApproxSmooth ε (Common.latticeOf B) γ fun i => toSpace (v i) :=
  ⟨fun h => ⟨⟨Common.linearIndependent_pt.2 h.1.2, h.1.1, hB.rk_latP.symm⟩, h.2⟩,
    fun h => ⟨⟨h.mem, Common.linearIndependent_pt.1 h.indep⟩, h.span_le⟩⟩

/-- P03, after Definition 1.4: vectors that approximate the filtration by minima of a lattice of rank `k`
within `γ` have norm at most `γ λ_k`. -/
theorem ApproxMinima.norm_le_lam {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F} {k : ℕ} {γ : ℝ} {v : Fin k → F} (h : IsDiscreteLattice X) (hγ : 0 ≤ γ)
    (hv : ApproxMinima X γ v) (i : Fin k) : ‖v i‖ ≤ γ * successiveMinimum X k := by
  have others : Module.finrank ℝ (span ℝ (v '' {i}ᶜ)) < k :=
    calc _ ≤ Fintype.card ({i}ᶜ : Set (Fin k)) := Set.image_eq_range .. ▸ finrank_range_le_card _
      _ < k := by rw [Fintype.card_compl_set]; simpa using i.pos
  obtain ⟨x, hx, outside, short⟩ := exists_notMem_norm_le_lam h (j := k) hv.card.le others
  obtain ⟨j, hj, le⟩ := hv.avoid hx outside
  obtain rfl : j = i := by_contra fun ne => hj (subset_span ⟨j, ne, rfl⟩)
  exact le.trans (by gcongr)

/-- PAPER. P03, after Definition 1.4: such vectors form a solution of `SIVP_γ`. -/
theorem sivp_of_minima (hγ : 0 ≤ γ) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {v}
    (h : (Common.MinimaFiltration n γ).IsSolution B v) : (Common.SIVP n γ).IsSolution B v :=
  ⟨h.1, (approxMinima_of_sol hB h).norm_le_lam (Common.isLat_latP B) hγ⟩

/-- PAPER. P03, after Definition 1.4; P02, after Definition 1.2: a shortest one among such vectors is a solution of
`SVP_γ`. -/
theorem svp_of_minima {B : RatMatrix n n} {v : Fin n → QVec n} (hB : Common.HasIndependentColumns B)
    (h : (Common.MinimaFiltration n γ).IsSolution B v) (i)
    (shortest : ∀ j, ‖toSpace (v i)‖ ≤ ‖toSpace (v j)‖) : (Common.SVP n γ).IsSolution B (v i) := by
  obtain ⟨y, mem, ne, norm_eq⟩ := hB.exists_shortest i.pos
  obtain ⟨j, -, short⟩ := (approxMinima_of_sol hB h).avoid (S := ⊥) mem (toSpace_eq_zero.not.2 ne)
  exact ⟨h.1.1 i, h.1.2.ne_zero i, (shortest j).trans (norm_eq ▸ short)⟩

/-- P02, after Definition 1.2, `SAP`: some vector lies outside the given subspace, and a shortest one among these
vectors is a solution. -/
theorem sap_of_shortest {B : RatMatrix n n} {v S} (hS : (SAP n γ).IsInstance (B, S))
    (h : (Common.MinimaFiltration n γ).IsSolution B v) :
    let W := span ℝ (toSpace '' {u | u ∈ S})
    (∃ i, toSpace (v i) ∉ W) ∧ ∀ i, toSpace (v i) ∉ W →
      (∀ j, toSpace (v j) ∉ W → ‖toSpace (v i)‖ ≤ ‖toSpace (v j)‖) →
        (SAP n γ).IsSolution (B, S) (v i) := by
  have approx := approxMinima_of_sol hS.1 h
  refine ⟨?_, fun i outside shortest => ⟨⟨h.1.1 i, outside⟩, fun y hy => ?_⟩⟩
  · obtain ⟨x, hx, outside⟩ := Set.not_subset.1 hS.2
    exact (approx.avoid hx outside).imp fun _ => And.left
  · obtain ⟨j, outside', short⟩ := approx.avoid hy.1 hy.2
    exact (shortest j outside').trans short

/-- P02, after Definition 1.2, `SMP`: the vectors in the order of their norms are a solution. -/
theorem smp_of_monotone (hγ : 0 ≤ γ) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {v}
    (h : (Common.MinimaFiltration n γ).IsSolution B v) (ordered : Monotone fun i => ‖toSpace (v i)‖) :
    (SMP n γ).IsSolution B v :=
  ⟨h.1, (approxMinima_of_sol hB h).norm_le (Common.isLat_latP B) hγ ordered⟩

theorem ApproxSmooth.sol (hB : Common.HasIndependentColumns B) (h : ApproxSmooth ε (Common.latticeOf B) γ (fam v)) :
    (SmoothingFiltration n ε γ).IsSolution B (toFn v) :=
  ⟨h.toIsFull.toFn hB, fun s hs x hx => spanLe_toFn (h.toIsFull.length_eq hB) _ ▸ h.span_le s hs x hx⟩

theorem ApproxSmooth.covers (hε : 0 < ε) (hε' : ε < 1) (hB : Common.HasIndependentColumns B)
    (h : ApproxSmooth ε (Common.latticeOf B) γ (fam v)) : End.Covers B γ ε (toFn v) := fun _ le h0 x hx =>
  spanLe_toFn (h.toIsFull.length_eq hB) _ ▸ h.sub hε hε' (Common.isLat_latP B) le h0 x hx

theorem spanLe_mono' {k} (u : Fin k → Vec (Fin n)) {r r' : ℝ} (h : r ≤ r') : spanOfShort u r ≤ spanOfShort u r' :=
  span_mono (Set.image_mono fun _ hi => le_trans hi h)

theorem minima_mono {B v} {γ' : ℝ} (h : (Common.MinimaFiltration n γ).IsSolution B v) (le : γ ≤ γ') :
    (Common.MinimaFiltration n γ').IsSolution B v :=
  ⟨h.1, fun x hx => spanLe_mono' _ (by gcongr) (h.2 x hx)⟩

theorem sivp_mono {B v} {γ' : ℝ} (h : (Common.SIVP n γ).IsSolution B v) (le : γ ≤ γ') :
    (Common.SIVP n γ').IsSolution B v :=
  ⟨h.1, fun i => (h.2 i).trans (mul_le_mul_of_nonneg_right le (lam_nonneg ..))⟩

theorem ApproxMinima.mono {k} {L : Submodule ℤ (Vec (Fin n))} {u : Fin k → Vec (Fin n)} {γ' : ℝ}
    (h : ApproxMinima L γ u) (le : γ ≤ γ') : ApproxMinima L γ' u :=
  ⟨h.toIsFull, fun x hx => spanLe_mono' u (by gcongr) (h.span_le x hx)⟩

theorem ApproxSmooth.mono {k} {L : Submodule ℤ (Vec (Fin n))} {u : Fin k → Vec (Fin n)} {γ' : ℝ}
    (h : ApproxSmooth ε L γ u) (le : γ ≤ γ') : ApproxSmooth ε L γ' u :=
  ⟨h.toIsFull, fun s hs x hx => spanLe_mono' u (by gcongr) (h.span_le s hs x hx)⟩

namespace Rand

private theorem dual_le {k : ℕ} {g : ℝ} (hg : g ≤ 2 ^ k) (hB : Common.HasIndependentColumns B) {u : QVec n}
    (h : toSpace u ∈ Euclid.dual (Common.latticeOf B) ∧
      ‖toSpace u‖ ≤ g / Euclid.normalizedDet (Common.latticeOf B)) :
    toSpace u ∈ Common.latticeOf B⁻¹ᵀ ∧ ‖toSpace u‖ ≤ 2 ^ (k + 2 * leafCount B⁻¹ᵀ) := by
  have lat_eq : Common.latticeOf B⁻¹ᵀ = dual (Common.latticeOf B) := hB.lat_inv_transpose
  have nd_le := hB.inv_transpose.nd_le_leafCount
  rw [lat_eq, (Common.isLat_latP B).nd_dual, one_div] at nd_le
  refine ⟨lat_eq ▸ h.1, h.2.trans ?_⟩
  rw [div_eq_mul_inv, pow_add]
  exact mul_le_mul hg nd_le (inv_pos.2 (Common.isLat_latP B).nd_pos).le (by positivity)

private theorem primal_le {k : ℕ} {g : ℝ} (hg : g ≤ 2 ^ k) (hB : Common.HasIndependentColumns B) {u : QVec n}
    (h : (HSVP n g).IsSolution B u) : leafCount u ≤ Common.solBd k B := by
  refine Common.le_solBd le_rfl h.1 (h.2.2.trans ?_)
  rw [pow_add]
  exact mul_le_mul hg hB.nd_le_leafCount (Common.isLat_latP B).nd_pos.le (by positivity)

/-- Appendix A.3: the size of a valid answer is bounded, as its vectors are short and their entries have a common
denominator; here for all rational bases (for Hermite forms it is `det ℒ`, `exists_eq_div_det_of_valid`). -/
theorem fits_hermiteSVPOrDual {k : ℕ} {g : ℝ} (hg : g ≤ 2 ^ k) : (HermiteSVPOrDual n g).Fits (ansBd k) := by
  rintro B ⟨u, b⟩ hB h
  have flag : leafCount b ≤ 2 := leafCount_bool_le b
  change leafCount u + leafCount b ≤ _
  unfold ansBd
  cases b
  · have primal : leafCount u ≤ Common.solBd k B := primal_le hg hB h
    omega
  · have ⟨mem, short⟩ := dual_le hg hB ⟨h.1, h.2.2⟩
    have dual : leafCount u ≤ Common.solBd k B⁻¹ᵀ := Common.le_solBd le_rfl mem short
    omega

@[inherit_doc fits_hermiteSVPOrDual]
theorem fits_primalDualPair {k : ℕ} {g g' : ℝ} (hg : g ≤ 2 ^ k) (hg' : g' ≤ 2 ^ k) :
    (PrimalDualPair n g g').Fits (ansBd k) := by
  rintro B ⟨u, w⟩ hB ⟨h, -, h'⟩
  have primal : leafCount u ≤ Common.solBd k B := primal_le hg hB h
  have dual : leafCount w ≤ Common.solBd k B⁻¹ᵀ := Common.le_solBd_fun hB.inv_transpose
    (fun i => (dual_le hg' hB (h' i)).1) fun i => (dual_le hg' hB (h' i)).2
  change leafCount u + leafCount w ≤ _
  unfold ansBd
  omega

/-- PAPER. P02 Appendix A.3, last paragraph: solutions of `HSVP^±_g` and bounded pairs do not exceed the size up to
which answers are read, for `g, g_* ≤ 2^k`. -/
theorem bitlen_le_ansBd {k : ℕ} {g g' : ℝ} (hg : g ≤ 2 ^ k) (hg' : g' ≤ 2 ^ k) {B : QMat n}
    (hB : Common.HasIndependentColumns B) :
    (∀ a, (HermiteSVPOrDual n g).IsSolution B a → leafCount a ≤ ansBd k B) ∧
      ∀ a, (PrimalDualPair n g g').IsSolution B a → leafCount a ≤ ansBd k B :=
  ⟨fun a => fits_hermiteSVPOrDual hg B a hB, fun a => fits_primalDualPair hg hg' B a hB⟩

theorem le_ansBd (k : ℕ) (B : QMat n) : Common.solBd k B ≤ ansBd k B :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end Rand

end QL.P02

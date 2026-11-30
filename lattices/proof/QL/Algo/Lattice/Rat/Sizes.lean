/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Basic
public import QL.Data.Arith.Digits
public import QL.Data.Matrix.Basic
import QL.LinAlg.Det.Entries
import QL.LinAlg.Positive.Factor
import QL.Lattice.Reduce.Gram.Size
import QL.Algo.Lattice.Rat.Space
import QL.Algo.Lattice.Rat.Frame
public import QL.Lattice.Euclid.Integer.Integral
import QLStatement.Base.Math.Measure
import QL.LinAlg.Matrix.Denominator
import QL.Lattice.Euclid.Integer.Points
import QL.Algo.Lattice.LLL
import QL.Lattice.Reduce.Reduced
public import QL.LinAlg.Gram.Definite
import QL.Analysis.Operator.Form
import QL.LinAlg.Form.Integer
import QL.LinAlg.Span.Basic

/-! # Sizes in rational lattices

Common denominators bound norms and determinants from below; short vectors and reduced bases have few bits. The
hypotheses are heights (`Low`) of `G⁻¹` and of the generators, and digits (`Brief`) of the bound for the norm. -/

public section

namespace QL

open Matrix Module Submodule RatLat

section Heights

variable {ι κ μ : Type} {V : Matrix κ ι ℚ} {C : Matrix μ ι ℚ} {a g v : ℕ}

/-- The coordinates of the vectors of a lattice have a common denominator. -/
theorem Ht.exists_den (hV : Ht v V) :
    ∃ D, 0 < D ∧ D ≤ 2 ^ v ∧ ∀ x ∈ span ℤ (Set.range V.row), ∀ j, Den D (x j) := by
  obtain ⟨D, pos, le, tame⟩ := ht_iff.1 hV
  refine ⟨D, pos, le, fun x hx j => ?_⟩
  induction hx using span_induction with
  | mem _ h => exact h.elim fun i e => e ▸ (tame i j).den
  | zero => exact .zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul z _ _ hx => simpa using (Den.intCast (d := 1) z).mul hx

/-- Lattice vectors with bounded coordinates. -/
theorem Ht.of_mem_span (hV : Ht v V) (mem : ∀ j, C j ∈ span ℤ (Set.range V.row)) (le : ∀ j k, |C j k| ≤ 2 ^ g) :
    Ht (v + g) C :=
  have ⟨D, pos, small, den⟩ := hV.exists_den
  ht_rat.2 ⟨D, pos, small.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)), fun j k =>
    ⟨den _ (mem j) k, (le j k).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))⟩⟩

variable [Fintype ι] {G : Matrix ι ι ℚ} {x : ι → ℚ}

/-- The inner products of the vectors of a lattice have a common denominator. -/
theorem Ht.exists_den_pair (hG : Ht a G) (hV : Ht v V) : ∃ D, 0 < D ∧ D ≤ 2 ^ (a + 2 * v) ∧
    ∀ x ∈ span ℤ (Set.range V.row), ∀ y ∈ span ℤ (Set.range V.row), Den D (G.bilin x y) := by
  obtain ⟨D, pos, le, den⟩ := hV.exists_den
  obtain ⟨E, pos', le', tame⟩ := ht_iff.1 hG
  refine ⟨D * (E * D), by positivity, ?_, fun x hx y hy => ?_⟩
  · grw [le, le']
    exact le_of_eq (by ring)
  · exact .sum fun j _ => (den x hx j).mul (.sum fun k _ => (tame j k).den.mul (den y hy k))

/-- The coordinates of a short vector, from `x_j² ≤ (G⁻¹)_jj ‖x‖²`. -/
theorem Ht.abs_le_of_quad_le [DecidableEq ι] (inv : Ht a G⁻¹) (hG : G.PosDef) (h : quad G x ≤ 2 ^ g) (j) :
    |x j| ≤ 2 ^ (a + g) := by
  refine abs_le_of_sq_le_sq ((coord_sq_le_mul hG (le_of_abs_le (inv.abs_le j j)) h).trans ?_) (by positivity)
  rw [← pow_add]
  exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

end Heights

/-! ## Norms of the vectors of reduced bases and of the nearest plane algorithm -/

section Reduced

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {r : ℚ}

/-- `‖b_j‖² ≤ n r` for the LLL-reduced basis, as the longest Gram-Schmidt vector does not grow. -/
theorem quad_lllRat_le (hG : G.PosDef) (le : ∀ i, G i i ≤ r) (j) : quadZ G (lllRat G j) ≤ n * r :=
  have ⟨unit, reduced⟩ := lllRat_spec hG
  have pos := posDef_rowsGram hG unit.ne_zero
  (rowsGram_apply_self _ j).ge.trans (reduced.size.diag_le_mul pos
    (gsSq_lllRat_le hG fun i => (gsSq_le_diag hG i).trans (le i)) j)

/-- `‖v‖² ≤ 2 ‖t‖² + n r` for the output `v` of the nearest plane algorithm, as `‖t - v‖² ≤ n r / 4`. -/
theorem quad_nearestPlane_le (hG : G.PosDef) (le : ∀ i, G i i ≤ r) (hr : 0 ≤ r) (t : Fin n → ℚ) :
    quadZ G (nearestPlane G t) ≤ 2 * quad G t + n * r := by
  have error : quad G (t - ratV (nearestPlane G t)) ≤ _ := nearestPlane_le hG le t
  have parallelogram := quad_add_add_quad_sub G t (t - ratV (nearestPlane G t))
  rw [sub_sub_cancel] at parallelogram
  linarith [hG.quad_nonneg (t + (t - ratV (nearestPlane G t))), mul_nonneg n.cast_nonneg hr]

end Reduced

/-! ## Determinants of sublattices -/

open Euclid InnerProductSpace Finset
open LinearMap.BilinForm (IsIntegralOn)

namespace RatLat

variable {ι M : Type} [Fintype ι] [AddCommGroup M] [QVecs M ι] [ZGen M] [LawfulZGen M] {G : Matrix ι ι ℚ}
  {N : Submodule ℤ M}
  {D : ℚ}

theorem detSq_pos (hG : G.PosDef) (hN : N.FG) : 0 < detSq G N := (posDef_gramOf hG hN).det_pos

/-- `det(N)² ≥ D^(-rk N)` if `D` is a denominator of the inner products. -/
theorem inv_pow_le_detSq (hG : G.PosDef) (hN : N.FG) (hD : 0 < D)
    (int : ∀ x ∈ N, ∀ y ∈ N, ∃ z : ℤ, D * G.bilin (toQ x) (toQ y) = z) : (D ^ finrank ℤ N)⁻¹ ≤ detSq G N := by
  simpa [detSq] using Matrix.inv_pow_le_det hD (detSq_pos hG hN) fun i j =>
    (int _ ((isBasis_zgen hN).mem i) _ ((isBasis_zgen hN).mem j)).imp fun _ e => (congrArg _ (gramQ_apply i j)).trans e

omit [AddCommGroup M] [QVecs M ι] [ZGen M] [LawfulZGen M] in
/-- `‖v‖² ≤ 2 ‖t‖² + k r` for the output `v` of the nearest plane algorithm for the basis `V` and the target `t`. -/
theorem quad_planeRows_le {k : ℕ} {V : Matrix (Fin k) ι ℚ} (hG : G.PosDef) (hV : LinearIndependent ℚ V.row) {r : ℚ}
    (le : ∀ i, gramQ G V i i ≤ r) (hr : 0 ≤ r) (t : ι → ℚ) :
    quad G (planeRows G V t) ≤ 2 * quad G t + k * r := by
  obtain ⟨e, f, h⟩ := exists_emb (ι → ℚ) hG
  have split := (h.isGram hV).norm_sub_pt_sq (h.sub_coordsQ_mem_orthogonal hV t) 0
  rw [map_zero, sub_zero, sub_zero, h.norm_sq] at split
  have projection : quad (gramQ G V) (coordsQ G V t) ≤ quad G t :=
    (Rat.cast_le (K := ℝ)).1 ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq split.symm)
  rw [← bilin_self, planeRows, bilin_vecMul, bilin_self]
  linarith [quad_nearestPlane_le (posDef_gramQ hG hV) le hr (coordsQ G V t)]

theorem diag_le_two_pow {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (j) : G j j ≤ 2 ^ leafCount G :=
  le_of_abs_le ((Ht.of_leafCount G).abs_le j j)

end RatLat

/-! ## Families -/

namespace Low

variable {Γ : Ctx} {ι κ μ : Γ.ι → Type} [∀ i, Fintype (ι i)] {G : ∀ i, Matrix (ι i) (ι i) ℚ}
  {V : ∀ i, Matrix (κ i) (ι i) ℚ} {r : Γ.ι → ℚ} {k : Γ.ι → ℕ}

@[poly] theorem gramQ (hG : Low Γ G) (hV : Low Γ V) (hι : PBd Γ fun i => Fintype.card (ι i)) :
    Low Γ fun i => gramQ (G i) (V i) := by
  simpa only [gramQ_eq] using (hV.mul hG hι).mul hV.transpose hι

omit [∀ i, Fintype (ι i)] in
/-- A common bound for the diagonal entries. -/
theorem exists_diag_le (hG : Low Γ G) : Γ.Bdd fun i m => ∀ j, G i j j ≤ 2 ^ m :=
  hG.imp fun _ _ ht j => le_of_abs_le (ht.abs_le j j)

@[poly high] theorem inv_one [∀ i, DecidableEq (ι i)] : Low Γ fun i => (1 : Matrix (ι i) (ι i) ℚ)⁻¹ := by
  simpa using one

section
variable [∀ i, DecidableEq (ι i)] (inv : Low Γ fun i => (G i)⁻¹) (hp : ∀ i, (G i).PosDef) (hr : Brief Γ r)
include inv hp hr

/-- The coordinates of short vectors are small. -/
theorem exists_abs_le : Γ.Bdd fun i m => ∀ x, quad (G i) x ≤ r i → ∀ j, |x j| ≤ 2 ^ m :=
  have ⟨_, ha, inv⟩ := inv
  have ⟨_, hg, digits⟩ := hr
  ⟨_, ha.add hg, fun i _ h => (inv i).abs_le_of_quad_le (hp i) (h.trans (le_of_abs_le (digits i).abs_le))⟩

@[inherit_doc exists_abs_le]
theorem exists_abs_int_le : Γ.Bdd fun i m => ∀ (z : ι i → ℤ), quad (G i) (fun j => z j) ≤ r i → ∀ j, |z j| ≤ 2 ^ m :=
  (inv.exists_abs_le hp hr).imp fun _ _ h _ short j => by exact_mod_cast h _ short j

/-- A matrix whose rows are short integer vectors. -/
theorem of_short_int {Z : ∀ i, Matrix (μ i) (ι i) ℤ} (short : ∀ i j, quad (G i) (fun l => Z i j l) ≤ r i) : Low Γ Z :=
  have ⟨_, hm, le⟩ := inv.exists_abs_int_le hp hr
  .of_int hm fun i j => le i _ (short i j)

/-- Integer matrices with short rows are small. -/
theorem small_rows [∀ i, Enumeration (μ i)] [∀ i, Enc (μ i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
    (hμ : PolyEnum Γ μ) (hι : PolyEnum Γ ι) :
    Small Γ (fun i => Matrix (μ i) (ι i) ℤ) fun i Z => ∀ j, quad (G i) (fun l => Z j l) ≤ r i :=
  have ⟨_, hm, le⟩ := inv.exists_abs_int_le hp hr
  (Small.matrix hμ hι (.int_abs_le_two_pow hm)).mono fun i _ short j => le i _ (short j)

/-- A matrix whose rows are short vectors of the lattice that the rows of `V` generate. -/
theorem of_short {C : ∀ i, Matrix (μ i) (ι i) ℚ} (hV : Low Γ V)
    (short : ∀ i j, C i j ∈ span ℤ (Set.range (V i).row) ∧ quad (G i) (C i j) ≤ r i) : Low Γ C :=
  have ⟨_, hm, le⟩ := inv.exists_abs_le hp hr
  have ⟨_, hv, ht⟩ := hV
  ⟨_, hv.add hm, fun i => (ht i).of_mem_span (fun j => (short i j).1) fun j => le i _ (short i j).2⟩

omit hr in
/-- The basis that the LLL algorithm returns. -/
theorem lllRows {V : ∀ i, Matrix (Fin (k i)) (ι i) ℚ} (hG : Low Γ G) (hV : Low Γ V)
    (hι : PBd Γ fun i => Fintype.card (ι i)) (hk : PBd Γ k) (indep : ∀ i, LinearIndependent ℚ (V i).row) :
    Low Γ fun i => lllRows (G i) (V i) := by
  obtain ⟨_, hr, le⟩ := (hG.gramQ hV hι).exists_diag_le
  refine inv.of_short hp (.mul (.natCast hk) (.two_pow hr)) hV fun i j => ⟨?_, ?_⟩
  · exact mem_span_iff_latticePoint.2 ⟨QL.lllRat (QL.gramQ (G i) (V i)) j,
      funext fun l => by simp [latticePoint_apply, RatLat.lllRows, mul_apply]⟩
  · rw [← bilin_self, show RatLat.lllRows (G i) (V i) j = _ from mul_apply_eq_vecMul .., bilin_vecMul, bilin_self]
    exact quad_lllRat_le (posDef_gramQ (hp i) (indep i)) (le i) j

end

end Low

namespace Small

variable {Γ : Ctx} {κ : Γ.ι → Type} {n : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
  {V : ∀ i, Matrix (κ i) (Fin (n i)) ℚ} {r : Γ.ι → ℚ} (hn : PBd Γ n) (inv : Low Γ fun i => (G i)⁻¹)
  (hp : ∀ i, (G i).PosDef) (hr : Brief Γ r)
include hn inv hp hr

/-- Short integer vectors are small. -/
theorem shortInt : Small Γ (fun i => Fin (n i) → ℤ) fun i z => quad (G i) (fun j => z j) ≤ r i :=
  have ⟨_, hm, le⟩ := inv.exists_abs_int_le hp hr
  (finPi hn (int_abs_le_two_pow hm)).mono le

/-- Short vectors of the lattice that the rows of `V` generate are small. -/
theorem shortIn (hV : Low Γ V) :
    Small Γ (fun i => Fin (n i) → ℚ) fun i x => x ∈ span ℤ (Set.range (V i).row) ∧ quad (G i) x ≤ r i :=
  have ⟨_, hm, le⟩ := inv.exists_abs_le hp hr
  have ⟨_, hv, ht⟩ := hV
  (finPi hn (rat hv hm)).mono fun i x h j =>
    have ⟨_, pos, small, den⟩ := (ht i).exists_den
    ⟨((den x h.1 j).den_le pos).trans small, le i x h.2 j⟩

omit hr in
/-- The output of the nearest plane algorithm is small. -/
theorem planeRows {k : Γ.ι → ℕ} {V : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℚ} {t : ∀ i, Fin (n i) → ℚ} (hG : Low Γ G)
    (hV : Low Γ V) (hk : PBd Γ k) (indep : ∀ i, LinearIndependent ℚ (V i).row) (ht : PBd Γ fun i => leafCount (t i)) :
    Small Γ _ fun i x => x = planeRows (G i) (V i) (t i) := by
  have dim := hn.of_le fun i => (Fintype.card_fin (n i)).le
  have target : Low Γ fun i => (of fun j (_ : Unit) => t i j)ᵀ := .transpose ⟨_, ht, fun _ => .col _⟩
  obtain ⟨a, ha, norm⟩ := (hG.gramQ target dim).exists_diag_le
  obtain ⟨b, hb, le⟩ := (hG.gramQ hV dim).exists_diag_le
  refine (shortIn hn inv hp (r := fun i => 2 * 2 ^ a i + k i * 2 ^ b i) (by poly) hV).mono ?_
  rintro i _ rfl
  refine ⟨mem_span_iff_latticePoint.2
    ⟨_, funext fun l => by simp [latticePoint_apply, RatLat.planeRows, vecMul, dotProduct]; rfl⟩,
    ?_⟩
  grw [quad_planeRows_le (hp i) (indep i) (le i) (by positivity), ← norm i (), gramQ_apply, bilin_self]
  rfl

end Small

/-- Integer matrices with short columns are small. -/
theorem Small.shortCols {Γ : Ctx} {μ ι : Γ.ι → Type} [∀ i, Enumeration (μ i)] [∀ i, Enc (μ i)] [∀ i, Enumeration (ι i)]
    [∀ i, Enc (ι i)] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)] (hμ : PolyEnum Γ μ)
    (hι : PolyEnum Γ ι) {r : Γ.ι → ℚ}
    (hr : Brief Γ r) : Small Γ (fun i => Matrix (μ i) (ι i) ℤ) fun i Z => ∀ j, ∑ l, (Z l j : ℚ) * Z l j ≤ r i :=
  have ⟨_, hm, le⟩ := Low.inv_one.exists_abs_int_le (fun _ => .one) hr
  (Small.matrix hμ hι (.int_abs_le_two_pow hm)).mono fun i Z short l j => le i (Z · j)
    ((quad_one _).trans_le (short j)) l

end QL

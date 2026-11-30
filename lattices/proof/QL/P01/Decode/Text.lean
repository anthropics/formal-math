/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Matrix.Inverse
public import QL.Lattice.Euclid.Integer.Points
public import QL.Algo.Lattice.Rat.GsList
public import QL.P01.Decode.Steps
public import QLStatement.P01.Text.Decoding.Lists
import QL.LinAlg.Hermite.Algorithm
public import QLStatement.Base.Lattice.Realized
import QL.Algo.Lattice.Given.Basic
import QL.Lattice.Euclid.Sub.Primitive
public import QL.LinAlg.Canonical.Solve

/-! # Construction 11.13 (list decoding): its objects in coordinates and in the Euclidean space -/

public section

namespace QL

open Matrix Module Euclid

variable {r g n k h : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {q : Given r} {b : Fin r → F}
  {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {τ : Fin r → ℚ} {w ϱ : ℝ} {W R : ℚ} {G : Matrix (Fin r) (Fin r) ℚ}

/-- The basis of `X` formed by that of `Λ` and the vectors `ζⁱ (t, 1)`. -/
@[expose]
noncomputable def kannanBasis (n : ℕ) (b : Fin r → F) (ζ : F ≃ₗᵢ[ℝ] F) (t : F) (w : ℝ) : Fin (r + n) → EmbSpace F n :=
  Fin.append (fun a => embInl n (b a)) fun i => embVec w ((ζ ^ (i : ℕ)) t) (EuclideanSpace.single i 1)

/-- The sublattice of the embedding lattice with the coordinates `Z`. -/
noncomputable abbrev embLat (n : ℕ) (b : Fin r → F) (ζ : F ≃ₗᵢ[ℝ] F) (τ : Fin r → ℚ) (w : ℝ) :
    Submodule ℤ (Fin (r + n) → ℤ) → Submodule ℤ (EmbSpace F n) := latOf (kannanBasis n b ζ (rationalPoint b τ) w)

private theorem sum_kannanBasis (t : F) (c : Fin (r + n) → ℝ) : ∑ i, c i • kannanBasis n b ζ t w i =
    embVec w (∑ a, c (.castAdd n a) • b a + ringAct ζ t (.toLp 2 fun j => c (.natAdd r j)))
      (.toLp 2 fun j => c (.natAdd r j)) := by
  simp [Fin.sum_univ_add, kannanBasis, embVec, embInl, ← WithLp.toLp_smul, ← WithLp.toLp_sum, ← prod_mk_sum,
    ringAct_apply, funext_iff, Pi.single_apply, mul_comm]

theorem latPoint_kannanBasis (t : F) (u : Fin (r + n) → ℤ) : latticePoint (kannanBasis n b ζ t w) u =
    embVec w (latticePoint b (headZ r n u) + ringAct ζ t (integerPoint (lastZ r n u)))
      (integerPoint (lastZ r n u)) := by
  simpa only [Int.cast_smul_eq_zsmul] using! sum_kannanBasis (b := b) (ζ := ζ) (w := w) t fun i => u i

theorem IsGram.isNear_iff (h : IsGram G b) (hϱ : 0 ≤ ϱ) (hR : ϱ ^ 2 = R) {x : Fin r → ℤ} :
    IsNear G τ R x ↔ ‖rationalPoint b τ - latticePoint b x‖ ≤ ϱ := by
  rw [← pt_intCast, ← map_sub, ← sq_le_sq₀ (norm_nonneg _) hϱ, h.norm_pt_sq, hR, Rat.cast_le]
  rfl

theorem mem_subringZ {c : Fin n → ℤ} : c ∈ subringZ n h ↔ ∀ j : Fin n, ¬2 ^ h ∣ (j : ℕ) → c j = 0 := by
  simp only [subringZ, Matrix.mem_span_row, funext_iff, vecMul_diagonal]
  exact ⟨fun ⟨z, hz⟩ j hj => by simp [← hz, hj], fun H => ⟨c, fun j => by split_ifs with hj <;> simp [*]⟩⟩

/-- Orthogonal projection to the span of the rows of `M` does not raise distances. -/
private theorem quad_sub_proj_le (hG : G.PosDef) {M : Matrix (Fin g) (Fin r) ℚ} {y : Fin r → ℚ} {c : Fin g → ℚ}
    (hc : (M * G * Mᵀ) *ᵥ c = (M * G) *ᵥ y) (z : Fin g → ℚ) : quad (M * G * Mᵀ) (z - c) ≤ quad G (y - z ᵥ* M) := by
  have e : y - z ᵥ* M = (-1 : ℚ) • (Mᵀ *ᵥ (z - c) + (Mᵀ *ᵥ c - y)) := by simp [mulVec_sub, mulVec_transpose]
  have h0 : G.bilin (Mᵀ *ᵥ (z - c)) (Mᵀ *ᵥ c - y) = 0 := by
    rw [bilin_apply, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, mulVec_mulVec, hc, sub_self,
      dotProduct_zero]
  rw [e, quad_smul_vec, quad_add hG.isSymm, h0, ← quad_conj, transpose_transpose]
  linarith [Matrix.PosSemidef.quad_nonneg hG.posSemidef (Mᵀ *ᵥ c - y)]

/-- The coordinates, in the basis `B`, of the orthogonal projection of `v` to the span of the rows of `B`. -/
@[expose]
noncomputable def projRows (G : Matrix (Fin r) (Fin r) ℚ) (B : Matrix (Fin g) (Fin r) ℤ) (v : Fin r → ℚ) : Fin g → ℚ :=
  (rowsGram G B)⁻¹ *ᵥ (ratM B * G) *ᵥ v

/-- Instruction 7 lists the points of `x₀ + D` near `t`, each once. -/
theorem nearAmong_spec (hG : G.PosDef) {B : Matrix (Fin g) (Fin r) ℤ} (hB : LinearIndependent ℤ B.row)
    (x₀ : Fin r → ℤ) :
    let l := nearAmong G τ R B x₀ (gsList (rowsGram G B) (projRows G B (τ - ratV x₀)) R)
    l.Nodup ∧ ∀ x, x ∈ l ↔ x - x₀ ∈ rowSpan B ∧ IsNear G τ R x := by
  have hΓ := posDef_rowsGram_of_indep hG hB
  refine ⟨(nodup_gsList.map fun a a' e => vecMul_injective_iff.2 hB (add_left_cancel e)).filter _, fun x => ?_⟩
  simp only [nearAmong, List.mem_filter, List.mem_map, decide_eq_true_eq, Matrix.mem_span_row, and_congr_left_iff,
    ← eq_sub_iff_add_eq']
  refine fun hx => ⟨fun ⟨a, _, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨a, ?_, e⟩⟩
  refine mem_gsList_of_quad_le hΓ (rowsGram_eq G B ▸
    (quad_sub_proj_le hG (M := ratM B) (y := τ - ratV x₀) ?_ (ratV a)).trans (hx.trans_eq' ?_) :)
  · rw [projRows, ← rowsGram_eq, mulVec_inv_cancel _ hΓ.isUnit_det]
  · obtain rfl := eq_sub_iff_add_eq'.1 e
    refine congrArg (quad G) (funext fun i => ?_)
    simp [vecMul, dotProduct, sub_sub]

/-- The basis of `D` that instruction 6 computes, as the rows of a matrix. -/
@[expose] noncomputable def reducedBasis (G : Matrix (Fin r) (Fin r) ℚ) (D : Submodule ℤ (Fin r → ℤ)) :
    Matrix (Fin (finrank ℤ D)) (Fin r) ℤ := lllRat (gramOf G D) * hnfOf D

/-- A unimodular matrix carries the HNF basis of `D` to a basis of `D`. -/
theorem basis_mul_hnfOf {D : Submodule ℤ (Fin r → ℤ)} {U : Matrix _ _ ℤ} (hU : IsUnit U.det) :
    LinearIndependent ℤ (U * hnfOf D).row ∧ rowSpan (U * hnfOf D) = D := by
  have hB : LinearIndependent ℤ (hnfOf D).row := (hnfBasis_spec rfl).1.linearIndependent
  exact ⟨linearIndependent_row_mul_of_isUnit hU hB, (span_row_mul_of_isUnit hU _).trans (rowSpan_basisOf D)⟩

/-- Instruction 6 computes an LLL-reduced basis of `D`. -/
theorem reducedBasis_spec (hG : G.PosDef) (D : Submodule ℤ (Fin r → ℤ)) : LinearIndependent ℤ (reducedBasis G D).row ∧
    rowSpan (reducedBasis G D) = D ∧ IsLLL (rowsGram G (reducedBasis G D)) := by
  obtain ⟨hU, hL⟩ :=
    lllRat_spec (Q := gramOf G D) (posDef_rowsGram_of_indep hG (hnfBasis_spec rfl).1.linearIndependent)
  refine ⟨(basis_mul_hnfOf hU).1, (basis_mul_hnfOf hU).2, ?_⟩
  simpa only [reducedBasis, gramOf, rowsGram_eq, Matrix.map_mul, transpose_mul, Matrix.mul_assoc] using hL

theorem firstRow_ne_zero {B : Matrix (Fin g) (Fin r) ℤ} (hB : LinearIndependent ℤ B.row) (hg : 0 < g) :
    firstRow B ≠ 0 ∧ firstRow B = B ⟨0, hg⟩ := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  have e : firstRow B = B 0 := by rw [firstRow, List.ofFn_succ]; rfl
  exact ⟨e ▸ hB.ne_zero 0, e⟩

/-- The first entry of the Gram matrix is `‖b₁‖²`. -/
theorem headD_diag_rowsGram (G : Matrix (Fin r) (Fin r) ℚ) (B : Matrix (Fin g) (Fin r) ℤ) :
    (List.ofFn (rowsGram G B).diag).headD 0 = quad G fun i => (firstRow B i : ℚ) := by
  cases g with
  | zero => simp [firstRow, quad_apply]
  | succ g =>
    rw [firstRow, List.ofFn_succ, List.ofFn_succ, List.headD_cons, List.headD_cons, quad_apply, dotProduct_mulVec,
      rowsGram_eq]
    rfl

/-- The test of instruction 2. -/
theorem lastZ_zSolve_iff {n : ℕ} {F : Submodule ℤ (Fin (r + n) → ℤ)} :
    lastZ r n (zSolve F (lastZ r n) (oneZ n)) = oneZ n ↔ oneZ n ∈ F.map (lastZ r n) :=
  ⟨fun solves => ⟨_, zSolve_mem (Submodule.FG.of_finite) .., solves⟩, map_zSolve (Submodule.FG.of_finite)⟩

/-- Step 4: if `‖b₁‖ > ϱ`, then `‖b̃_i‖² > 2^(-(i-1)) ϱ²` (indices from `0` here). -/
theorem lt_two_pow_mul_gsSq (hG : G.PosDef) (D : Submodule ℤ (Fin r → ℤ))
    (h : R < quad G fun i => (firstRow (reducedBasis G D) i : ℚ)) (i : Fin (finrank ℤ D)) :
    R < 2 ^ (i : ℕ) * gsSq (rowsGram G (reducedBasis G D)) i := by
  obtain ⟨hB, -, hL⟩ := reducedBasis_spec hG D
  rw [(firstRow_ne_zero hB i.pos).2] at h
  generalize reducedBasis G D = B at h hB hL
  generalize finrank ℤ D = g at i B h hB hL
  obtain _ | g := g
  · exact i.elim0
  refine h.trans_le (le_of_eq_of_le ?_ (hL.first_le (posDef_rowsGram_of_indep hG hB) i))
  simp only [rowsGram_eq, ← gramQ_eq]
  rfl

private theorem lastCoord_latPoint (hw : 0 < w) (t : F) (u : Fin (r + n) → ℤ) :
    lastCoord w (latticePoint (kannanBasis n b ζ t w) u) = integerPoint (lastZ r n u) := by
  rw [latPoint_kannanBasis, lastCoord_embVec hw.ne']

private theorem inner_embVec (y y' : F) (c c' : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (embVec w y c) (embVec w y' c') = inner ℝ y y' + w ^ 2 * inner ℝ c c' := by
  simp [embVec, inner_smul_left, inner_smul_right, sq, mul_assoc]

private theorem Given.Realizes.gram_kannanBasis (hq : q.Realizes b Λ ζ) (hW : w ^ 2 = W) :
    gram ℝ (kannanBasis n b ζ (rationalPoint b τ) w) = (q.kannan n τ W).G.map (Rat.cast : ℚ → ℝ) := by
  let P : Matrix (Fin r) (Fin (r + n)) ℚ :=
    of fun a => Fin.append ((1 : Matrix _ _ ℚ) a) fun i => (q.Z ^ (i : ℕ) *ᵥ τ) a
  let e : Fin (r + n) → EuclideanSpace ℝ (Fin n) := Fin.append 0 fun j => EuclideanSpace.single j 1
  have h (i) : kannanBasis n b ζ (rationalPoint b τ) w i = embVec w (rationalPoint b (P *ᵥ Pi.single i 1)) (e i) := by
    induction i using Fin.addCases with
    | left a => simp [kannanBasis, embInl_apply w, e, P, pt_apply, one_apply, apply_ite (Rat.cast (K := ℝ))]
    | right j =>
      have : P.col (.natAdd r j) = (q.pow j).Z *ᵥ τ := by ext; simp [P, Given.pow]
      simp [kannanBasis, e, (hq.pow j).zeta τ, this]
  ext i j
  rw [gram_apply, h, h, inner_embVec, hq.inner_pt, sesq_mulVec, hW]
  change _ = (((Pᵀ * q.G * P + W • diagonal (Fin.append 0 1) :) i j : ℚ) : ℝ)
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [bilin_apply, e, diagonal_apply, EuclideanSpace.inner_single_left, apply_ite (Rat.cast (K := ℝ)), eq_comm]
  simp [Fin.ext_iff]
  omega

private theorem linearIndependent_kannanBasis (hb : LinearIndependent ℝ b) (hw : 0 < w) (t : F) :
    LinearIndependent ℝ (kannanBasis n b ζ t w) := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  rw [sum_kannanBasis] at hc
  have h1 := congr(lastCoord w $hc)
  rw [lastCoord_embVec hw.ne', map_zero] at h1
  induction i using Fin.addCases with
  | left a => exact Fintype.linearIndependent_iff.1 hb _ (by simpa [h1] using congr(($hc).fst)) a
  | right j => exact congr($h1 j)

theorem latOf_meetZ (hq : q.Realizes b Λ ζ) (hw : 0 < w) (Z : Submodule ℤ (Fin (r + n) → ℤ)) :
    latOf b (meetZ Z) = meet Λ (embLat n b ζ τ w Z) := by
  have key {u} (hu : lastZ r n u = 0) : latticePoint (kannanBasis n b ζ (rationalPoint b τ) w) u = embInl n
    (latticePoint b (headZ r n u)) := by
    rw [latPoint_kannanBasis, hu, map_zero integerPoint, map_zero, add_zero, embInl_apply]
  ext y
  refine ⟨?_, fun ⟨_, u, hu, e⟩ => ?_⟩
  · rintro ⟨_, ⟨u, ⟨hu, h0⟩, rfl⟩, rfl⟩
    exact ⟨hq.lat_eq ▸ ⟨_, trivial, rfl⟩, u, hu, key h0⟩
  · have h0 : lastZ r n u = 0 := integerPoint_injective <| by
      rw [← lastCoord_latPoint (b := b) hw, e, map_zero integerPoint]
      exact ((mem_img_embInl (Λ := ⊤) hw.ne').1 ⟨y, trivial, rfl⟩).2
    exact ⟨_, ⟨u, ⟨hu, h0⟩, rfl⟩, congr(($((key h0).symm.trans e)).fst)⟩

variable [NeZero n]

private theorem integerPoint_oneZ : integerPoint (oneZ n) = ringOne n := by
  ext j; simp [integerPoint, oneZ]

private theorem shiftMatrix_mulVec (y : Fin n → ℚ) : (WithLp.toLp 2 fun j => ((shiftMatrix n *ᵥ y) j : ℝ)) =
    zetaIso n (.toLp 2 fun j => (y j : ℝ)) := by
  ext j
  have e (i : Fin n) : shiftMatrix n j i = if i = j - 1 then if j = 0 then -1 else 1 else 0 := by
    have := i.2
    have := j.2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp only [shiftMatrix, of_apply, Fin.ext_iff, Fin.coe_sub_one, Fin.val_zero]
    grind
  simp only [zetaIso_apply, mulVec, dotProduct, e]
  split_ifs <;> simp

/-- `q.kannan` gives the embedding lattice. -/
theorem Given.Realizes.kannan (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ) (hw : 0 < w) (hW : w ^ 2 = W) :
    (q.kannan n τ W).Realizes (kannanBasis n b ζ (rationalPoint b τ) w) (Euclid.kannan n Λ ζ (rationalPoint b τ) w)
    (embZeta n ζ) := by
  have ht := hΛ.pow_apply_sp (hq.lat_eq ▸ pt_mem_sp τ)
  refine ⟨⟨hq.gram_kannanBasis hW, linearIndependent_kannanBasis hq.linearIndependent hw _⟩, ?_, fun x => ?_⟩
  · ext u
    rw [mem_kannan ht hw.ne', ← hq.lat_eq]
    refine ⟨?_, fun ⟨h1, y, _, h2⟩ => ?_⟩
    · rintro ⟨x, -, rfl⟩
      rw [lastCoord_latPoint hw, latPoint_kannanBasis, fst_embVec, add_sub_cancel_right]
      exact ⟨fun j => ⟨_, rfl⟩, _, trivial, rfl⟩
    · choose c hc using h1
      have e1 : headZ r n (Fin.append y c) = y := funext (Fin.append_left y c)
      have e2 : integerPoint (lastZ r n (Fin.append y c)) = lastCoord w u := by ext j; simp [integerPoint, lastZ, hc]
      exact ⟨Fin.append y c, trivial, by rw [latPoint_kannanBasis, e1, e2, h2, sub_add_cancel, embVec_lastCoord hw.ne']⟩
  · have e1 (a) : ((q.kannan n τ W).Z *ᵥ x) (.castAdd n a) = (q.Z *ᵥ fun a => x (.castAdd n a)) a := by
      simp [Given.kannan, mulVec, dotProduct, Fin.sum_univ_add]
    have e2 (j) : ((q.kannan n τ W).Z *ᵥ x) (.natAdd r j) = (shiftMatrix n *ᵥ fun j => x (.natAdd r j)) j := by
      simp [Given.kannan, mulVec, dotProduct, Fin.sum_univ_add]
    rw [pt_apply _ (_ *ᵥ x), pt_apply _ x, sum_kannanBasis, sum_kannanBasis, ← pow_one (embZeta n ζ),
      embZeta_pow_embVec,
      map_add, ← ringAct_zeta_pow ht]
    simp only [e1, e2, shiftMatrix_mulVec, ← pt_apply, hq.zeta, pow_one]

theorem oneZ_mem_map_iff (hw : 0 < w) (Z : Submodule ℤ (Fin (r + n) → ℤ)) : oneZ n ∈ Z.map (lastZ r n) ↔
    ∃ u ∈ embLat n b ζ τ w Z, lastCoord w u = ringOne n := by
  simp only [latOf, Submodule.mem_map, exists_exists_and_eq_and, lastCoord_latPoint hw, ← integerPoint_oneZ,
    integerPoint_injective.eq_iff]

theorem embVec_basePoint_mem {Z : Submodule ℤ (Fin (r + n) → ℤ)} (h1 : oneZ n ∈ Z.map (lastZ r n)) :
    embVec w (rationalPoint b τ - latticePoint b (basePoint Z)) (ringOne n) ∈ embLat n b ζ τ w Z := by
  refine ⟨_, zSolve_mem (Submodule.FG.of_finite) (lastZ r n) (oneZ n), ?_⟩
  rw [latPoint_kannanBasis, map_zSolve (Submodule.FG.of_finite) h1, integerPoint_oneZ, basePoint, map_neg,
    sub_neg_eq_add, add_comm]
  simp [ringAct_apply]

theorem latOf_inf_comap (hw : 0 < w) (Z : Submodule ℤ (Fin (r + n) → ℤ)) (hh : 2 ^ h ∣ n) :
    embLat n b ζ τ w (Z ⊓ (subringZ n h).comap (lastZ r n)) =
      embLat n b ζ τ w Z ⊓ overSubring n w h := by
  have key (u) : latticePoint
    (kannanBasis n b ζ (rationalPoint b τ) w) u ∈ overSubring n w h ↔ lastZ r n u ∈ subringZ n h := by
    simp [mem_overSubring, lastCoord_latPoint hw, mem_subring hh, mem_subringZ, mem_integerLattice_iff_coords,
      integerPoint]
  ext
  exact ⟨fun ⟨u, hu, e⟩ => ⟨⟨u, hu.1, e⟩, e ▸ (key u).2 hu.2⟩, fun ⟨⟨u, hu, e⟩, a⟩ => ⟨u, ⟨hu, (key u).1 (e ▸ a)⟩, e⟩⟩

end QL

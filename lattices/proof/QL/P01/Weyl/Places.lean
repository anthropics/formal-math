/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Forms
import QL.P01.Weyl.Decomp
import QL.LinAlg.Positive.Complex
import QL.P01.Weyl.Corner
import QL.P01.Form.Orbit
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected
import QL.LinAlg.Tensor.Two
import QL.P01.Weyl.Irreducible
import QL.P01.Weyl.Tab
public import QL.P01.Weyl.Rep

/-! # The metrics at a place; the unitary group and unit flag vectors

The metric at a place with values in `𝕜` is the form `ρ(H)` for the Gram matrix `H` of the metric of `U`; the columns of
a frame `g` are a basis that is orthonormal for `H`. -/

public section

namespace QL

/-! ## Independence of the place (Remark 20.3, Proposition 20.6 (c), Theorem 20.16 (b)) -/

section Places

open Matrix

open scoped ComplexOrder MatrixOrder

variable {δ : ℕ} {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : Rep δ ι} {ρ' : Rep δ κ} {H g : Matrix (Fin δ) (Fin δ) 𝕜}

theorem Rep.posDef_mat (ρ : Rep δ ι) (hH : H.PosDef) : (ρ.mat H).PosDef := by
  refine (PosSemidef.posDef_iff_isUnit ?_).2 (ρ.isUnit_mat hH.isUnit)
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hH.posSemidef.nonneg
  rw [star_eq_conjTranspose, mat_mul, mat_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

theorem posDef_wordMat {ι : Type} [Fintype ι] {d : ι → ℕ} (hH : H.PosDef) : (wordMat d H).PosDef := by
  classical exact mat_wordRep (d := d) H ▸ (wordRep δ d).posDef_mat hH

/-- PAPER. Remark 20.3: there is a basis that is orthonormal for a given metric (the inverse of the positive square root
of the Gram matrix); it is real if the metric is. -/
theorem exists_frame (hH : H.PosDef) : ∃ g : Matrix (Fin δ) (Fin δ) 𝕜, gᴴ * H * g = 1 ∧ (H.IsSymm → gᴴ = gᵀ) := by
  set R := CFC.sqrt H
  have hR : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hsq : R * R = H := CFC.sqrt_mul_sqrt_self _ hH.posSemidef.nonneg
  have hu : IsUnit R.det := isUnit_of_mul_isUnit_right (det_mul R R ▸ hsq ▸ hH.det_pos.ne'.isUnit)
  refine ⟨R⁻¹, ?_, fun hsymm => ?_⟩
  · rw [hR.inv.isHermitian.eq, ← hsq, nonsing_inv_mul_cancel_left _ _ hu, mul_nonsing_inv _ hu]
  · have hs : R = Rᵀ := CFC.sqrt_unique (by rw [← transpose_mul, hsq, hsymm]) hR.transpose.nonneg
    rw [hR.inv.isHermitian.eq, transpose_nonsing_inv, ← hs]

/-- Remark 20.3: a frame is invertible, so it commutes with the equivariant maps. -/
theorem isUnit_of_frame (hg : gᴴ * H * g = 1) : IsUnit g := .of_mul_eq_one_right _ hg

/-- Remark 20.3: a frame carries the standard inner products to the metrics that `H` induces. (It commutes with the
equivariant maps by the definition of `IsEquivariant`.) -/
theorem Rep.form_mat_mulVec (ρ : Rep δ ι) (hg : gᴴ * H * g = 1) (x y : ι → 𝕜) :
    star (ρ.mat g *ᵥ y) ⬝ᵥ ρ.mat H *ᵥ ρ.mat g *ᵥ x = star y ⬝ᵥ x := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← mat_conjTranspose, ← mat_mul, ← mat_mul, hg,
    mat_one, one_mulVec]

section

variable {X Y : Submodule 𝕜 (ι → 𝕜)}

private theorem Rep.Invariant.forall_iff (hX : ρ.Invariant X) (hg : IsUnit g) {p : (ι → 𝕜) → Prop} :
    (∀ x ∈ X, p x) ↔ ∀ x ∈ X, p (ρ.mat g *ᵥ x) := by
  refine ⟨fun h x hx => h _ (hX g hg x hx), fun h x hx => ?_⟩
  have := h _ (hX g⁻¹ (isUnit_nonsing_inv_iff.2 hg) x hx)
  rwa [mulVec_mulVec, ← Rep.mat_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hg), Rep.mat_one,
    one_mulVec] at this

/-- Remark 20.3: the same subrepresentations are orthogonal for the standard inner product and for the metric. -/
theorem Rep.Invariant.orthogonal_iff (hX : ρ.Invariant X) (hY : ρ.Invariant Y) (hH : H.PosDef) :
    (∀ x ∈ X, ∀ y ∈ Y, star y ⬝ᵥ ρ.mat H *ᵥ x = 0) ↔ ∀ x ∈ X, ∀ y ∈ Y, star y ⬝ᵥ x = 0 := by
  obtain ⟨g, hg, -⟩ := exists_frame hH
  rw [hX.forall_iff (isUnit_of_frame hg)]
  refine forall₂_congr fun x _ => ?_
  rw [hY.forall_iff (isUnit_of_frame hg)]
  simp only [ρ.form_mat_mulVec hg]

/-- Remark 20.3: equivariant maps have the same norms for the standard inner products and for the metrics: the same
relations `r` hold between the squares of the lengths of `A x` and of `x`. -/
theorem IsEquivariant.forall_form_iff {A : Matrix κ ι 𝕜} (hA : IsEquivariant ρ ρ' A) (hX : ρ.Invariant X)
    (hH : H.PosDef) (r : 𝕜 → 𝕜 → Prop) :
    (∀ x ∈ X, r (star (A *ᵥ x) ⬝ᵥ ρ'.mat H *ᵥ A *ᵥ x) (star x ⬝ᵥ ρ.mat H *ᵥ x)) ↔
      ∀ x ∈ X, r (star (A *ᵥ x) ⬝ᵥ A *ᵥ x) (star x ⬝ᵥ x) := by
  obtain ⟨g, hg, -⟩ := exists_frame hH
  rw [hX.forall_iff (isUnit_of_frame hg)]
  refine forall₂_congr fun x _ => ?_
  rw [ρ.form_mat_mulVec hg, hA.mulVec_mat, ρ'.form_mat_mulVec hg]

end

/-! ### The norm of a rational map -/

omit [DecidableEq ι] [DecidableEq κ] in
theorem stdNorm_nonneg (X : Submodule ℚ (ι → ℚ)) (R : Matrix κ ι ℚ) : 0 ≤ stdNorm X R := Real.sInf_nonneg fun _ h => h.1

omit [DecidableEq ι] [DecidableEq κ] in
theorem stdNorm_le_iff {X : Submodule ℚ (ι → ℚ)} {R : Matrix κ ι ℚ} {c : ℝ} (hc : 0 ≤ c) : stdNorm X R ≤ c ↔
    ∀ x ∈ extQ ℝ X, (R.map Rat.cast *ᵥ x) ⬝ᵥ R.map Rat.cast *ᵥ x ≤ c ^ 2 * (x ⬝ᵥ x) := by
  have h0 {σ : Type} [Fintype σ] (x : σ → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have e {c : ℝ} (hc : 0 ≤ c) (x : ι → ℝ) (y : κ → ℝ) : √(y ⬝ᵥ y) ≤ c * √(x ⬝ᵥ x) ↔ y ⬝ᵥ y ≤ c ^ 2 * (x ⬝ᵥ x) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (h0 x)]
  refine ⟨fun h x hx => (e hc ..).1 ?_, fun h => csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc, fun x hx => (e hc ..).2 (h x hx)⟩⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hp : 0 < √(x ⬝ᵥ x) := Real.sqrt_pos.2 ((h0 x).lt_of_ne' (mt dotProduct_self_eq_zero.1 hx0))
  refine (div_le_iff₀ hp).1 (le_trans (le_csInf ?_ fun c hc => (div_le_iff₀ hp).2 (hc.2 x hx)) h)
  refine ⟨√(∑ j, ∑ i, (R j i : ℝ) ^ 2), Real.sqrt_nonneg _, fun y _ => ?_⟩
  rw [e (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    simpa [sq, mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (R j i : ℝ)) y

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem ratCast_mulVec_star (A : Matrix κ ι ℚ) (x : ι → 𝕜) : A.map Rat.cast *ᵥ star x = star (A.map Rat.cast *ᵥ x) :=
  (comp_ratCast_mulVec (starRingEnd 𝕜) A x).symm

omit [DecidableEq ι] [DecidableEq κ] in
open RCLike in
/-- A bound for a rational matrix holds on `X ⊗ 𝕜` if and only if it holds on `X ⊗ ℝ`. -/
private theorem re_le_iff {X : Submodule ℚ (ι → ℚ)} {R : Matrix κ ι ℚ} {c : ℝ} :
    (∀ x ∈ extQ 𝕜 X, re (star (R.map Rat.cast *ᵥ x) ⬝ᵥ R.map Rat.cast *ᵥ x) ≤ c * re (star x ⬝ᵥ x)) ↔
      ∀ x ∈ extQ ℝ X, (R.map Rat.cast *ᵥ x) ⬝ᵥ R.map Rat.cast *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  have hsq {σ : Type} [Fintype σ] (x : σ → 𝕜) : re (star x ⬝ᵥ x) = (re ∘ x) ⬝ᵥ (re ∘ x) + (im ∘ x) ⬝ᵥ (im ∘ x) := by
    simp [dotProduct, Finset.sum_add_distrib]
  simp only [hsq, comp_ratCast_mulVec, mem_extQ_iff]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e₁ : re ∘ (ofReal : ℝ → 𝕜) ∘ x = x := funext fun _ => ofReal_re _
    have e₂ : im ∘ (ofReal : ℝ → 𝕜) ∘ x = 0 := funext fun _ => ofReal_im _
    simpa [e₁, e₂] using h _ ((comp_ratCast_mulVec (algebraMap ℝ 𝕜) _ x).symm.trans (congrArg (ofReal ∘ ·) hx))
  · rw [mul_add]
    exact add_le_add (h _ (by rw [← comp_ratCast_mulVec, hx])) (h _ (by rw [← comp_ratCast_mulVec, hx]))

/-- After (20.3): a rational equivariant map satisfies the same bounds at every place as for the standard inner
products. -/
theorem IsEquivariant.form_le_iff {X : Submodule ℚ (ι → ℚ)} {R : Matrix κ ι ℚ} (hR : IsEquivariant ρ ρ' R)
    (hX : ρ.Invariant X) (hH : H.PosDef) (c : ℝ) :
    (∀ x ∈ extQ 𝕜 X, RCLike.re (star (R.map Rat.cast *ᵥ x) ⬝ᵥ ρ'.mat H *ᵥ R.map Rat.cast *ᵥ x) ≤
      c * RCLike.re (star x ⬝ᵥ ρ.mat H *ᵥ x)) ↔
      ∀ x ∈ extQ ℝ X, (R.map Rat.cast *ᵥ x) ⬝ᵥ R.map Rat.cast *ᵥ x ≤ c * (x ⬝ᵥ x) :=
  (hR.map_ratCast.forall_form_iff hX.extQ hH fun a b => RCLike.re a ≤ c * RCLike.re b).trans re_le_iff

namespace DecompHyp

variable {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ} {ν ν' : Shape δ}
  {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℚ} {π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℤ}
  (h : DecompHyp ν ν' lam R π)

omit [LinearOrder 𝒜] in
private theorem star_mem_piece {α : 𝒜} {x : Tab ν × Tab ν' → 𝕜} (hx : x ∈ piece 𝕜 R α) : star x ∈ piece 𝕜 R α := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨star y, comp_mem_V (starRingEnd 𝕜) hy, ratCast_mulVec_star ..⟩

/-- Proposition 20.6 (c): at every place the sum of the `I_α` is orthogonal. -/
theorem form_eq_zero (h : DecompHyp ν ν' lam R π) (hH : H.PosDef) {α α' : 𝒜} (hne : α ≠ α') {x y : Tab ν × Tab ν' → 𝕜}
    (hx : x ∈ piece 𝕜 R α) (hy : y ∈ piece 𝕜 R α') : star y ⬝ᵥ (pairRep ν ν').mat H *ᵥ x = 0 :=
  ((h.invariant_piece α).orthogonal_iff (h.invariant_piece α') hH).2
    (fun _ hx _ hy => h.orthogonal hne.symm (star_mem_piece hy) hx) x hx y hy

/-- Proposition 20.6 (c): at every place `|R_α x|_v² = Π_α |x|_v²` on `I_α`. -/
theorem form_mulVec (h : DecompHyp ν ν' lam R π) (hH : H.PosDef) {α : 𝒜} {x : Tab ν × Tab ν' → 𝕜}
    (hx : x ∈ piece 𝕜 R α) :
    star ((R α).map Rat.cast *ᵥ x) ⬝ᵥ (tabRep (lam α)).mat H *ᵥ (R α).map Rat.cast *ᵥ x =
      pieceNorm R α * (star x ⬝ᵥ (pairRep ν ν').mat H *ᵥ x) :=
  ((h.hom α).1.map_ratCast.forall_form_iff (h.invariant_piece α) hH fun a b => a = pieceNorm R α * b).2
    (fun x hx => ratCast_mulVec_star (R α) x ▸ h.mulVec_dotProduct_mulVec _ hx) x hx

include h in
/-- `|R_α x|² ≤ Π_α |x|²`, as `R_α R_α* = Π_α`. -/
theorem sq_mulVec_le (α : 𝒜) (x : Tab ν × Tab ν' → ℝ) :
    ((R α).map Rat.cast *ᵥ x) ⬝ᵥ (R α).map Rat.cast *ᵥ x ≤ pieceNorm R α * (x ⬝ᵥ x) := by
  set y := (R α).map Rat.cast *ᵥ x with hy
  set z := (R α)ᵀ.map (Rat.cast : ℚ → ℝ) *ᵥ y with hz
  have adj (w) : w ⬝ᵥ z = ((R α).map Rat.cast *ᵥ w) ⬝ᵥ y := by
    rw [hz, transpose_map, dotProduct_mulVec, vecMul_transpose]
  have hzz : z ⬝ᵥ z = pieceNorm R α * (y ⬝ᵥ y) := by
    rw [adj, hz, h.mulVec_transpose_mulVec (h.mulVec_mem_V α x), smul_dotProduct, smul_eq_mul]
  have cauchy : (x ⬝ᵥ z) ^ 2 ≤ (x ⬝ᵥ x) * (z ⬝ᵥ z) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x z
  rw [adj, hzz, sq, ← mul_assoc, mul_comm (x ⬝ᵥ x)] at cauchy
  obtain h0 | h0 := eq_or_ne y 0
  · rw [h0, zero_dotProduct]
    exact mul_nonneg (Rat.cast_nonneg.2 (h.pieceNorm_pos α).le) (dotProduct_self_star_nonneg x)
  · exact le_of_mul_le_mul_right cauchy (dotProduct_self_star_pos_iff.2 h0)

/-- Theorem 20.16 (b): `‖R_α‖² = Π_α`, as equality holds in `sq_mulVec_le` on `I_α ≠ 0`. -/
theorem stdNorm_eq (h : DecompHyp ν ν' lam R π) (α : 𝒜) : stdNorm (VV ν ν' ℚ) (R α) = √(pieceNorm R α) := by
  have hp : (0 : ℝ) ≤ pieceNorm R α := Rat.cast_nonneg.2 (h.pieceNorm_pos α).le
  refine le_antisymm ((stdNorm_le_iff (Real.sqrt_nonneg _)).2 fun x _ => ?_)
    (Real.sqrt_le_iff.2 ⟨stdNorm_nonneg .., ?_⟩)
  · rw [Real.sq_sqrt hp]
    exact h.sq_mulVec_le α x
  · obtain ⟨x, hx, e⟩ := (h.map_piece (F := ℝ) α).ge hw_mem_V
    have h0 : x ≠ 0 := fun h0 => isHighest_hw.ne_zero (by rw [← e, h0, map_zero])
    have hle := (stdNorm_le_iff (stdNorm_nonneg ..)).1 (le_refl (stdNorm _ (R α))) x (extQ_VV.ge (h.piece_le α hx))
    rw [h.mulVec_dotProduct_mulVec x hx] at hle
    exact le_of_mul_le_mul_right hle (dotProduct_self_star_pos_iff.2 h0)

end DecompHyp

end Places

/-! ## The unitary group; unit flag vectors (Fact 20.2, Remark 20.3, Definition 15.10) -/

section Unitary

open Matrix

variable {δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ν ν' : Shape δ} {d : ι → ℕ}

/-- Remark 20.3, last sentence: a square matrix is a unitary matrix times an upper triangular one. -/
theorem exists_unitary_mul_upper {𝕜 : Type} [RCLike 𝕜] (g : Matrix (Fin δ) (Fin δ) 𝕜) :
    ∃ κ ∈ unitaryGroup (Fin δ) 𝕜, ∃ b : Matrix (Fin δ) (Fin δ) 𝕜, b.IsUpperTriangular ∧ g = κ * b := by
  let f : Fin δ → EuclideanSpace 𝕜 (Fin δ) := fun j => WithLp.toLp 2 fun i => g i j
  have h : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin δ)) = Fintype.card (Fin δ) := by simp
  let s := EuclideanSpace.basisFun (Fin δ) 𝕜
  refine ⟨_, s.toMatrix_orthonormalBasis_mem_unitary (InnerProductSpace.gramSchmidtOrthonormalBasis h f), _,
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular h f, ?_⟩
  rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toMatrix_mul_toMatrix]
  ext i j
  simp [Module.Basis.toMatrix_apply, s, f]

/-- Fact 20.2 (Unitary group): `U(δ)` preserves the standard Hermitian inner products. -/
theorem Rep.mat_mem_unitaryGroup (ρ : Rep δ ι) {κ : Matrix (Fin δ) (Fin δ) ℂ} (h : κ ∈ unitaryGroup (Fin δ) ℂ) :
    ρ.mat κ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at h ⊢
  rw [← ρ.mat_conjTranspose, ← ρ.mat_mul, h, ρ.mat_one]

theorem Rep.continuous_mat (ρ : Rep δ ι) : Continuous (ρ.mat : Matrix (Fin δ) (Fin δ) ℂ → Matrix ι ι ℂ) := by
  refine continuous_matrix fun i j => ?_
  simp only [Rep.mat, map_apply, evalAt, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  fun_prop

/-- The restriction of a representation to `U(δ)`. -/
@[expose] noncomputable def Rep.unitaryHom (ρ : Rep δ ι) : unitaryGroup (Fin δ) ℂ →* Matrix ι ι ℂ where
  toFun κ := ρ.mat κ.1
  map_one' := ρ.mat_one
  map_mul' κ κ' := ρ.mat_mul κ.1 κ'.1

section
open MvPolynomial

variable {P : MvPolynomial (Fin δ × Fin δ) ℂ}

/-- A polynomial that vanishes on a polynomial family of matrices for the parameters in a product of infinite sets
vanishes on the whole family. -/
private theorem ev_family {σ : Type} (M : Matrix (Fin δ) (Fin δ) (MvPolynomial σ ℂ)) {s : Set ℂ} (hs : s.Infinite)
    (h : ∀ z, (∀ i, z i ∈ s) → ev (M.map (eval z)) P = 0) (z : σ → ℂ) : ev (M.map (eval z)) P = 0 := by
  have e (z : σ → ℂ) : ev (M.map (eval z)) P = eval z (aeval (fun p => M p.1 p.2) P) := by
    clear h
    induction P using MvPolynomial.induction_on <;> simp_all [ev]
  rw [e, MvPolynomial.funext_set (q := 0) (fun _ => s) (fun _ => hs) fun z hz => (e z).symm.trans
    ((h z fun i => hz i trivial).trans (map_zero _).symm), map_zero]

/-- The Hermitian matrices are Zariski dense: `H + t H'` is Hermitian for real `t`, and any matrix for `t = i`. -/
theorem ev_eq_zero_of_isHermitian (h : ∀ H : Matrix (Fin δ) (Fin δ) ℂ, H.IsHermitian → ev H P = 0)
    (γ : Matrix (Fin δ) (Fin δ) ℂ) : ev γ P = 0 := by
  let M : Matrix (Fin δ) (Fin δ) (MvPolynomial Unit ℂ) :=
    ((realPart γ).1).map C + (X () : MvPolynomial Unit ℂ) • ((imaginaryPart γ).1).map C
  have e (z : Unit → ℂ) : M.map (eval z) = (realPart γ).1 + z () • (imaginaryPart γ).1 := by
    ext
    simp [M]
  rw [← realPart_add_I_smul_imaginaryPart γ, ← e fun _ => Complex.I]
  refine ev_family M (Set.infinite_range_of_injective Complex.ofReal_injective) (fun z hz => h _ ?_) _
  obtain ⟨t, ht⟩ := hz ()
  rw [e, ← ht]
  exact (realPart γ + t • imaginaryPart γ).2

/-- `U(δ)` is Zariski dense: a polynomial that vanishes on it vanishes at the `u D u*` with `D` diagonal. -/
theorem ev_eq_zero_of_unitary (h : ∀ κ ∈ unitaryGroup (Fin δ) ℂ, ev κ P = 0) (γ : Matrix (Fin δ) (Fin δ) ℂ) :
    ev γ P = 0 := by
  refine ev_eq_zero_of_isHermitian (fun H hH => ?_) γ
  let u := hH.eigenvectorUnitary
  have e (z : Fin δ → ℂ) :
      (u.1.map C * diagonal X * (star u).1.map C).map (eval z) = u.1 * diagonal z * (star u).1 := by
    simp [Matrix.map_mul, diagonal_map, Function.comp_def]
  have hs : (Metric.sphere (0 : ℂ) 1).Infinite :=
    IsPreconnected.infinite_of_nontrivial (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _ _)
      ⟨1, by simp, -1, by simp, by norm_num⟩
  have e' : H = u.1 * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (star u).1 := hH.spectral_theorem
  rw [e', ← e]
  refine ev_family _ hs (fun z hz => h _ ?_) _
  rw [e]
  refine mul_mem (mul_mem u.2 ?_) (star u).2
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  simp [Complex.mul_conj', mem_sphere_zero_iff_norm.1 (hz i)]

/-- A subspace that the unitary matrices preserve is a subrepresentation. -/
theorem Rep.invariant_of_unitary (ρ : Rep δ ι) {W : Submodule ℂ (ι → ℂ)}
    (h : ∀ κ ∈ unitaryGroup (Fin δ) ℂ, ∀ x ∈ W, ρ.mat κ *ᵥ x ∈ W) : ρ.Invariant W :=
  fun γ _ x hx => mulVec_mem_of_dense (fun κ hκ => h κ hκ x hx) fun _ hQ => ev_eq_zero_of_unitary hQ γ

end

/-- Remark 20.3, last sentence: the upper triangular factor maps `𝗉_ν` to a multiple of `𝗉_ν`; so a flag vector is a
multiple of one that is formed from a unitary basis, relative to any basis `g`. -/
private theorem exists_smul_wordVal_mul {g : Matrix (Fin δ) (Fin δ) ℂ} (hg : IsUnit g) (x : Matrix (Fin δ) (Fin δ) ℂ) :
    ∃ κ ∈ unitaryGroup (Fin δ) ℂ, ∃ c : ℂ, wordVal ν.len x = c • wordVal ν.len (g * κ) := by
  obtain ⟨κ, hκ, b, hb, e⟩ := exists_unitary_mul_upper (g⁻¹ * x)
  refine ⟨κ, hκ, _, Eq.trans ?_ (wordVal_mul_block ν.len_le _ (t := b) fun _ _ _ h h' => hb (h'.trans_le h))⟩
  rw [Matrix.mul_assoc, ← e, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 hg)]

/-- Fact 20.2 (Unitary group): `U(δ)` acts irreducibly on `V_ν(ℂ)`. -/
theorem eq_bot_or_eq_V_of_unitary {W : Submodule ℂ (Tab ν → ℂ)} (hW : W ≤ V ν ℂ)
    (h : ∀ κ ∈ unitaryGroup (Fin δ) ℂ, ∀ x ∈ W, wordMat ν.len κ *ᵥ x ∈ W) : W = ⊥ ∨ W = V ν ℂ :=
  (irreducibleOn_V ν).eq_bot_or_eq W hW (Rep.invariant_of_unitary _ (by simpa only [mat_wordRep] using h))

/-! ### Unit flag vectors -/

theorem IsFlagTensor.map {ι : Type} [Fintype ι] {d : ι → ℕ} {F F' : Type*} [Field F] [Field F'] (f : F →+* F')
    {p : Word δ d → F} (h : IsFlagTensor d p) : IsFlagTensor d fun A => f (p A) := by
  obtain ⟨z, x, hx, rfl⟩ := h
  exact ⟨f z, x.map f, hx.map f.mapMatrix, funext fun A => by simp [wordVal_map]⟩

section UnitFlags

open scoped ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] [Algebra 𝕜 ℂ] {H g : Matrix (Fin δ) (Fin δ) 𝕜}

theorem isUnit_map_of_frame (hg : gᴴ * H * g = 1) : IsUnit (g.map (algebraMap 𝕜 ℂ)) :=
  (isUnit_of_frame hg).map (algebraMap 𝕜 ℂ).mapMatrix

theorem IsUnitFlag.smul {p : Word δ d → ℂ} (h : IsUnitFlag d H p) {z : ℂ} (hz : ‖z‖ = 1) : IsUnitFlag d H (z • p) := by
  obtain ⟨⟨w, x, hx, rfl⟩, h⟩ := h
  exact ⟨⟨z * w, x, hx, smul_smul ..⟩, by rw [hermitianProduct_smul_right, h, hz, one_pow, mul_one]⟩

variable [StarModule 𝕜 ℂ]

/-- Remark 20.3: the orthonormal basis carries the standard inner product to the metric. -/
theorem herm_wordMat_mulVec (hg : gᴴ * H * g = 1) (x : Word δ d → ℂ) :
    hermitianProduct (wordMat d H) (wordMat d (g.map (algebraMap 𝕜 ℂ)) *ᵥ x) = (star x ⬝ᵥ x).re := by
  rw [wordMat_map, ← hermitianProduct_conjTranspose_mul_mul, ← mat_wordRep, ← mat_wordRep, ← Rep.mat_conjTranspose,
    ← Rep.mat_mul, ← Rep.mat_mul, hg, Rep.mat_one, hermitianProduct_apply, Matrix.map_one _ (map_zero _) (map_one _),
    sesq_apply, one_mulVec]
  rfl

theorem isUnitFlag_wordVal (hg : gᴴ * H * g = 1) {κ : Matrix (Fin δ) (Fin δ) ℂ} (hκ : κ ∈ unitaryGroup (Fin δ) ℂ) :
    IsUnitFlag ν.len H (wordVal ν.len (g.map (algebraMap 𝕜 ℂ) * κ)) := by
  refine ⟨⟨1, _, (isUnit_map_of_frame hg).mul (.of_mul_eq_one _ hκ.2), (one_smul _ _).symm⟩, ?_⟩
  have e := congrFun₂ (mem_unitaryGroup_iff'.1 ((tabRep ν).mat_mem_unitaryGroup hκ)) (top ν) (top ν)
  rw [mat_wordRep, one_apply_eq] at e
  rw [wordVal_mul, herm_wordMat_mulVec hg, funext (wordVal_apply ν.len_le κ)]
  exact congrArg Complex.re e

/-- Remark 20.3: in a basis that is orthonormal for the metric (the columns of `g`) the unit flag vectors are the
`z κ 𝗉_ν` with `κ ∈ U(δ)` and `|z| = 1` (`wordVal_eq_mulVec_hw`). -/
theorem isUnitFlag_iff (hg : gᴴ * H * g = 1) {p : Tab ν → ℂ} : IsUnitFlag ν.len H p ↔
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ κ ∈ unitaryGroup (Fin δ) ℂ, p = z • wordVal ν.len (g.map (algebraMap 𝕜 ℂ) * κ) := by
  refine ⟨?_, fun ⟨z, hz, κ, hκ, e⟩ => e ▸ (isUnitFlag_wordVal hg hκ).smul hz⟩
  rintro ⟨⟨z, x, -, rfl⟩, h⟩
  obtain ⟨κ, hκ, c, e⟩ := exists_smul_wordVal_mul (ν := ν) (isUnit_map_of_frame hg) x
  rw [e, smul_smul] at h ⊢
  rw [hermitianProduct_smul_right, (isUnitFlag_wordVal hg hκ).2, mul_one, pow_eq_one_iff_of_nonneg (norm_nonneg _)
    two_ne_zero] at h
  exact ⟨_, h, κ, hκ, rfl⟩

theorem isCompact_unitFlag (hH : H.PosDef) (ν : Shape δ) : IsCompact {p | IsUnitFlag ν.len H p} := by
  obtain ⟨g, hg, -⟩ := exists_frame hH
  have hc : Continuous fun q : ℂ × Matrix (Fin δ) (Fin δ) ℂ => q.1 • wordVal ν.len (g.map (algebraMap 𝕜 ℂ) * q.2) := by
    simp only [wordVal_eq_mulVec_hw, ← mat_wordRep]
    exact continuous_fst.smul (((tabRep ν).continuous_mat.comp (by fun_prop)).matrix_mulVec continuous_const)
  convert ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_iff_compactSpace.2 compactSpace_unitaryGroup)).image hc
  ext p
  simp [isUnitFlag_iff hg, eq_comm (a := p), and_assoc]

theorem span_unitFlag (hH : H.PosDef) (ν : Shape δ) : Submodule.span ℂ {p | IsUnitFlag ν.len H p} = V ν ℂ := by
  obtain ⟨g, hg, -⟩ := exists_frame hH
  refine le_antisymm (Submodule.span_mono fun _ h => h.1) ?_
  rw [V, VW_eq_span, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨κ, hκ, c, e⟩ := exists_smul_wordVal_mul (ν := ν) (isUnit_map_of_frame hg) x
  exact e ▸ Submodule.smul_mem _ c (Submodule.subset_span (isUnitFlag_wordVal hg hκ))

/-- Lemma 15.11 (a): the unit flag vectors of shape `ν + ν'` are products of unit flag vectors; both are formed from the
same basis, and the second is scaled to norm one. -/
theorem IsUnitFlag.exists_tensorOfTwo (hH : H.PosDef) {p : Tab (ν + ν') → ℂ} (h : IsUnitFlag (ν + ν').len H p) :
    ∃ a b, IsUnitFlag ν.len H a ∧ IsUnitFlag ν'.len H b ∧ p = tensorOfTwo a b ∘ Tab.addEquiv ν ν' := by
  obtain ⟨⟨z, x, hx, rfl⟩, h⟩ := h
  have e : hermitianProduct (wordMat (ν + ν').len H) (wordVal (ν + ν').len x) =
      hermitianProduct (wordMat ν.len H) (wordVal ν.len x) * hermitianProduct (wordMat ν'.len H)
        (wordVal ν'.len x) := by
    have := (reindex_addEquiv ν ν').mat_eq H
    rw [Rep.mat_kron, mat_wordRep, mat_wordRep, mat_wordRep] at this
    rw [this, wordVal_add, hermitianProduct_submatrix]
    exact hermitianProduct_kronecker (posDef_wordMat hH).isHermitian _ _
  rw [hermitianProduct_smul_right, e] at h
  obtain ⟨β, hβ⟩ : ∃ β, β = hermitianProduct (wordMat ν'.len H) (wordVal ν'.len x) := ⟨_, rfl⟩
  rw [← hβ] at h
  have h0 : 0 < β := (hβ ▸ hermitianProduct_nonneg (posDef_wordMat hH).posSemidef _ : 0 ≤ β).lt_of_ne'
    fun h' => by simp [h'] at h
  have h1 : (√β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h0).ne'
  refine ⟨(z * √β) • wordVal ν.len x, (√β : ℂ)⁻¹ • wordVal ν'.len x, ⟨⟨_, x, hx, rfl⟩, ?_⟩, ⟨⟨_, x, hx, rfl⟩, ?_⟩,
    funext fun A => ?_⟩
  · rw [hermitianProduct_smul_right, ← h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt h0.le]
    ring
  · rw [hermitianProduct_smul_right, ← hβ, norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt h0.le,
      inv_mul_cancel₀ h0.ne']
  · simp only [wordVal_add, tensorOfTwo_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- The unit flag vectors of shape `ν + ν` are the squares of those of shape `ν`. -/
theorem isUnitFlag_add_self_iff (hH : H.PosDef) {p : Tab (ν + ν) → ℂ} :
    IsUnitFlag (ν + ν).len H p ↔ ∃ a, IsUnitFlag ν.len H a ∧ p = tensorOfTwo a a ∘ Tab.addEquiv ν ν := by
  obtain ⟨g, hg, -⟩ := exists_frame hH
  have e (w : ℂ) (x : Matrix (Fin δ) (Fin δ) ℂ) :
      tensorOfTwo (w • wordVal ν.len x) (w • wordVal ν.len x) ∘ Tab.addEquiv ν ν = w ^ 2 • wordVal (ν + ν).len x :=
    funext fun A => by simp [wordVal_add, tensorOfTwo_apply, sq, mul_assoc]
  simp only [isUnitFlag_iff hg]
  constructor
  · rintro ⟨z, hz, κ, hκ, rfl⟩
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
    rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hz
    exact ⟨_, ⟨w, hz, κ, hκ, rfl⟩, (e ..).symm⟩
  · rintro ⟨_, ⟨w, hw, κ, hκ, rfl⟩, rfl⟩
    exact ⟨_, by rw [norm_pow, hw, one_pow], κ, hκ, e ..⟩

end UnitFlags

variable {H : Matrix (Fin δ) (Fin δ) ℝ}

theorem IsUnitFlag.star {p : Word δ d → ℂ} (h : IsUnitFlag d H p) : IsUnitFlag d H (star p) :=
  ⟨h.1.map (starRingEnd ℂ), (hermitianProduct_star ..).trans h.2⟩

/-- A nonzero flag vector over `ℝ` is a multiple of a real unit flag vector. -/
theorem IsFlagTensor.exists_isUnitFlag (hH : H.PosDef) {p : Word δ d → ℝ} (h : IsFlagTensor d p) (h0 : p ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ IsUnitFlag d H (castVec (algebraMap ℝ ℂ) (z • p)) := by
  have hp : 0 < p ⬝ᵥ wordMat d H *ᵥ p := (posDef_wordMat hH).dotProduct_mulVec_pos h0
  refine ⟨(√(p ⬝ᵥ wordMat d H *ᵥ p))⁻¹, by positivity, IsFlagTensor.map (algebraMap ℝ ℂ) ?_, ?_⟩
  · obtain ⟨z, x, hx, rfl⟩ := h
    exact ⟨_, x, hx, smul_smul ..⟩
  · rw [hermitianProduct_ofReal, quad_smul_vec, inv_pow, Real.sq_sqrt hp.le, quad_apply, inv_mul_cancel₀ hp.ne']

end Unitary

end QL

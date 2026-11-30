/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Square.ChartNorm
public import QL.P01.Square.Components
public import QL.P01.Major.Weyl
public import QL.P01.Round.Rounding
import QL.P01.WeylLattice.Integral
import QL.P01.Weyl.Decomp
import QL.P01.Weyl.Full
import QL.P01.WeylLattice.Products
import QL.P01.Weyl.Tab
public import QLStatement.P01.Lemmas.Descent.Chart
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Positive.Sup
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Positive.NormLe

/-! # Lemma 21.9 -/

public section

/-! ## Lemma 21.8 for the unitary group and the spaces `V_ν(ℂ)`, and at a real place -/

namespace QL.Square

open Matrix
open scoped Kronecker

variable {δ : ℕ} {ν μ : Shape δ}

/-- Proof of Lemma 21.9: `Π_α = |σ_α|²`. -/
theorem homInner_eq_len_sq {ι : Type} [Fintype ι] (R : Matrix (Tab μ) ι ℚ) :
    (homInner R R : ℝ) = len (sigmaOf ℂ R) ^ 2 := by
  rw [len_sq]
  simp [homInner, mul_apply, sigmaOf, hw, sq]

/-- Proof of Proposition 21.13, Step 3: `R_α' (γ ⊗ γ) σ_α` is `Π_α γ 𝗉` for `α' = α` and `0` otherwise; hence
`Π_α [f]_α(γ 𝗉) = f((γ ⊗ γ) σ_α)`. -/
theorem dotProduct_mat_sigma {𝒜 : Type} [Fintype 𝒜] [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}
    {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ} {π} (h : DecompHyp ν ν lam R π) (α : 𝒜)
    (γ : Matrix (Fin δ) (Fin δ) ℂ) (f : Tab ν × Tab ν → ℂ) :
    ((R α).map Rat.cast *ᵥ f) ⬝ᵥ wordVal (lam α).len γ = f ⬝ᵥ (pairRep ν ν).mat γ *ᵥ sigmaOf ℂ (R α) := by
  have moved := (Hom.transpose (h.hom α)).1.map_ratCast.mulVec_mat γ (hw (lam α) ℂ)
  rw [mat_wordRep, ← wordVal_eq_mulVec_hw, ← sigmaOf_eq] at moved
  have mem : (pairRep ν ν).mat γ *ᵥ sigmaOf ℂ (R α) ∈ piece ℂ R α := ⟨_, wordVal_mem_VW γ, moved⟩
  have same : (R α).map Rat.cast *ᵥ (pairRep ν ν).mat γ *ᵥ sigmaOf ℂ (R α) =
      (pieceNorm R α : ℂ) • wordVal (lam α).len γ := moved ▸ h.mulVec_transpose_mulVec (wordVal_mem_VW γ)
  have other (α') (ne : α' ≠ α) : (R α').map Rat.cast *ᵥ (pairRep ν ν).mat γ *ᵥ sigmaOf ℂ (R α) = 0 :=
    h.mulVec_eq_zero ne mem
  rw [← h.sum_mulVec (h.piece_le α mem), Finset.sum_eq_single α (fun α' _ ne => by
    rw [other α' ne, mulVec_zero, smul_zero]) (by simp), same, mulVec_smul,
    inv_smul_smul₀ (Rat.cast_ne_zero.2 (h.pieceNorm_pos α).ne'), transpose_map, mulVec_transpose, dotProduct_comm f,
    ← dotProduct_mulVec, dotProduct_comm]

variable {R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ} (hR : R ∈ HomTo (pairRep ν ν) (VV ν ν ℚ) μ)

section Unitary

include hR

theorem rank_sigmaOf_le : (Matrix.ofPairs (sigmaOf ℂ R)).rank ≤ dimV ν :=
  (rank_ofPairs_le (sigmaOf_mem hR)).trans_eq finrank_V

/-- Lemma 21.8 for `U(δ)`, `V_ν`, `V_μ`, `R` and `𝗉_μ` (proof of Lemma 21.9, condition (iii)). -/
theorem exists_finset_unitary : ∃ 𝒩 : Finset (unitaryGroup (Fin δ) ℂ), 𝒩.Nonempty ∧
    𝒩.card ≤ 4 * max (dimV ν) (dimV μ) ^ 2 ∧
    ∀ (u : Tab μ → ℂ) (b : ℝ), (∀ κ ∈ 𝒩, ‖u ⬝ᵥ wordVal μ.len κ.1‖ ≤ b) → ∀ y ∈ V ν ℂ, ∀ y' ∈ V ν ℂ,
      ‖u ⬝ᵥ R.map Rat.cast *ᵥ tensorOfTwo y y'‖ ≤
        (dimV μ : ℝ) / dimV ν * nucNorm (sigmaOf ℂ R) * b * (len y * len y') := by
  obtain ⟨𝒩, h₀, h₁, h₂⟩ := finite_orbit (isIrredUnitary_VW (ν.row_of_le le_rfl))
    (isIrredUnitary_VW (μ.row_of_le le_rfl)) (R.map Rat.cast) (fun _ _ _ _ => extQ_VW.le (Hom.mulVec_mem hR _))
    (fun κ x _ y _ => by
      have h := hR.1.map_ratCast.mulVec_mat κ.1 (tensorOfTwo x y)
      rwa [Rep.mat_kron, kronecker_mulVec_tensorOfTwo] at h)
    hw_mem_V (by simp [len, hw]) (sigmaOf_mem hR) fun _ _ _ _ => by
      rw [inn_mulVec, sigmaOf_eq]
      congr 2
      ext
      simp
  simp only [finrank_V] at h₁ h₂
  refine ⟨𝒩, h₀, h₁.trans ?_, fun u b hb y hy y' hy' => (h₂ u y hy y' hy').trans ?_⟩
  · have := Nat.pow_le_pow_left (le_max_left (dimV ν) (dimV μ)) 2
    have := Nat.pow_le_pow_left (le_max_right (dimV ν) (dimV μ)) 2
    have := pow_pos (dimV_pos ν) 2
    omega
  · gcongr
    refine Finset.sup'_le _ _ fun κ hκ => ?_
    simpa only [wordVal_eq_mulVec_hw, ← mat_wordRep] using! hb κ hκ

/-- Proof of Proposition 21.13, Step 3, for one map `R` with `R R* = Π`: the form `[f] ∘ R`, `[f] = f ∘ R* / Π`, is
bounded by the values of `f` at finitely many pairs `(γ a_i, γ b_i)` of unit vectors, as
`Π |[f](γ 𝗉)| = |f((γ ⊗ γ) σ)| ≤ ‖σ‖₁ b`. -/
theorem exists_finset_pairs
    (value : ∀ γ f, (R.map Rat.cast *ᵥ f) ⬝ᵥ wordVal μ.len γ = f ⬝ᵥ (pairRep ν ν).mat γ *ᵥ sigmaOf ℂ R) :
    ∃ Z : Finset ((Tab ν → ℂ) × (Tab ν → ℂ)),
    Z.card ≤ 4 * max (dimV ν) (dimV μ) ^ 2 * dimV ν ∧
    (∀ z ∈ Z, z.1 ∈ V ν ℂ ∧ z.2 ∈ V ν ℂ ∧ len z.1 = 1 ∧ len z.2 = 1) ∧
    ∀ (f : Tab ν × Tab ν → ℂ) (b : ℝ), 0 ≤ b → (∀ z ∈ Z, ‖f ⬝ᵥ tensorOfTwo z.1 z.2‖ ≤ b) → ∀ y ∈ V ν ℂ, ∀ y' ∈ V ν ℂ,
      ‖((homInner R R : ℂ)⁻¹ • R.map (Rat.cast : ℚ → ℂ) *ᵥ f) ⬝ᵥ R.map Rat.cast *ᵥ tensorOfTwo y y'‖ ≤
        (dimV μ : ℝ) / dimV ν * (Matrix.ofPairs (sigmaOf ℂ R)).rank * b * (len y * len y') := by
  obtain ⟨𝒩, -, h₁, h₂⟩ := exists_finset_unitary hR
  obtain ⟨a, a', hs⟩ := exists_svd (sigmaOf ℂ R)
  have hV := isIrredUnitary_VW (ν.row_of_le le_rfl)
  have unit (κ) {x} (hx : len x = 1) : len ((tabRep ν).unitaryHom κ *ᵥ x) = 1 :=
    (len_eq_of_inn (inn_mulVec_unitary (hV.unitary κ) x x)).trans hx
  refine ⟨(𝒩 ×ˢ Finset.univ).image fun q => ((tabRep ν).mat q.1.1 *ᵥ a q.2, (tabRep ν).mat q.1.1 *ᵥ a' q.2),
    Finset.card_image_le.trans ?_, Finset.forall_mem_image.2 fun q _ => ?_, fun f b hb hf y hy y' hy' => ?_⟩
  · simpa using Nat.mul_le_mul h₁ (rank_sigmaOf_le hR)
  · exact ⟨hV.invariant _ _ (hs.left_mem (sigmaOf_mem hR) _), hV.invariant _ _ (hs.right_mem (sigmaOf_mem hR) _),
      unit _ (hs.left.len_eq _), unit _ (hs.right.len_eq _)⟩
  have value_le (κ) (hκ : κ ∈ 𝒩) : ‖f ⬝ᵥ (pairRep ν ν).mat κ.1 *ᵥ sigmaOf ℂ R‖ ≤ nucNorm (sigmaOf ℂ R) * b := by
    rw [nucNorm_eq_sum, Finset.sum_mul]
    conv_lhs => rw [hs.eq, mulVec_sum, dotProduct_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [mulVec_smul, dotProduct_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hs.pos i).le, Rep.mat_kron,
      kronecker_mulVec_tensorOfTwo]
    exact mul_le_mul_of_nonneg_left (hf ((tabRep ν).mat κ.1 *ᵥ a i, (tabRep ν).mat κ.1 *ᵥ a' i)
      (Finset.mem_image.2 ⟨(κ, i), Finset.mk_mem_product hκ (Finset.mem_univ i), rfl⟩)) (hs.pos i).le
  refine (h₂ _ ((len (sigmaOf ℂ R) ^ 2)⁻¹ * (nucNorm (sigmaOf ℂ R) * b)) (fun κ hκ => ?_) y hy y' hy').trans ?_
  · rw [smul_dotProduct, value, norm_smul, norm_inv, ← Complex.ofReal_ratCast, homInner_eq_len_sq, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (value_le κ hκ) (by positivity)
  · have h : nucNorm (sigmaOf ℂ R) ^ 2 / len (sigmaOf ℂ R) ^ 2 ≤ (Matrix.ofPairs (sigmaOf ℂ R)).rank :=
      div_le_of_le_mul₀ (sq_nonneg _) (Nat.cast_nonneg _) (tensor_norms _).1
    calc _ = (dimV μ : ℝ) / dimV ν * (nucNorm (sigmaOf ℂ R) ^ 2 / len (sigmaOf ℂ R) ^ 2) * b * (len y * len y') := by
          ring
      _ ≤ _ := by gcongr

end Unitary

/-- The coordinates `x_Q` after the change of basis `g`. -/
private noncomputable def frame (ν : Shape δ) (g : Matrix (Fin δ) (Fin δ) ℝ) : Matrix (SST ν) (Tab ν) ℂ :=
  (wordMat ν.len (g.map (algebraMap ℝ ℂ))).submatrix Subtype.val id

section Frame

variable {H g : Matrix (Fin δ) (Fin δ) ℝ} {y y' : Tab ν → ℂ}

private theorem yM_frame (hy : y ∈ V ν ℂ) : yM ν ℂ *ᵥ frame ν g *ᵥ y = wordMat ν.len (g.map (algebraMap ℝ ℂ)) *ᵥ y :=
  have mem : wordMat ν.len (g.map (algebraMap ℝ ℂ)) *ᵥ y ∈ V ν ℂ := by
    simpa only [mat_wordRep] using! invariant_VW.mulVec_mem (g.map (algebraMap ℝ ℂ)) hy
  (yMat_mulVec_coord mem :)

private theorem frame_wordVal (κ : Matrix (Fin δ) (Fin δ) ℂ) :
    frame ν g *ᵥ wordVal ν.len κ = ssVal ν (g.map (algebraMap ℝ ℂ) * κ) :=
  funext fun Q => by rw [ssVal, wordVal_mul]; rfl

private theorem herm_frame (hg : gᴴ * H * g = 1) (hy : y ∈ V ν ℂ) :
    hermitianProduct (ssForm ν H) (frame ν g *ᵥ y) = len y ^ 2 := by
  have e : (yM ν ℝ).map (algebraMap ℝ ℂ) = yM ν ℂ := by ext; simp
  rw [ssForm, hermitianProduct_pull, e, yM_frame hy, herm_wordMat_mulVec hg, len_sq]
  simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]

private theorem exists_frame_eq (hg : gᴴ * H * g = 1) (x : SST ν → ℂ) : ∃ y ∈ V ν ℂ, frame ν g *ᵥ y = x := by
  have h : wordMat ν.len (g.map (algebraMap ℝ ℂ))⁻¹ *ᵥ yM ν ℂ *ᵥ x ∈ V ν ℂ := by
    simpa only [mat_wordRep] using! invariant_VW.mulVec_mem (g.map (algebraMap ℝ ℂ))⁻¹ (yMat_mulVec_mem x)
  refine ⟨_, h, yMat_injective ((yM_frame h).trans ?_)⟩
  rw [mulVec_mulVec, ← wordMat_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isUnit_map_of_frame hg)),
    wordMat_one, one_mulVec]

include hR

private theorem ssR_frame (hy : y ∈ V ν ℂ) (hy' : y' ∈ V ν ℂ) :
    ssR ℂ R *ᵥ tensorOfTwo (frame ν g *ᵥ y) (frame ν g *ᵥ y') = frame μ g *ᵥ R.map Rat.cast *ᵥ tensorOfTwo y y' := by
  have e : ssR ℂ R = (R.map Rat.cast * (yM ν ℂ ⊗ₖ yM ν ℂ)).submatrix Subtype.val id := by
    ext; simp [ssMap, mul_apply]
  have h := hR.1.map_ratCast.mulVec_mat (g.map (algebraMap ℝ ℂ)) (tensorOfTwo y y')
  rw [Rep.mat_kron, kronecker_mulVec_tensorOfTwo, mat_wordRep, mat_wordRep, ← yM_frame hy, ← yM_frame hy',
    ← kronecker_mulVec_tensorOfTwo, mulVec_mulVec] at h
  exact e ▸ funext fun Q => congrFun h Q.1

private theorem ssAdj_frame {w : Tab μ → ℂ} (hw : w ∈ V μ ℂ) :
    (ssAdj R).map Rat.cast *ᵥ frame μ g *ᵥ w = (frame ν g ⊗ₖ frame ν g) *ᵥ Rᵀ.map Rat.cast *ᵥ w := by
  have e : (ssAdj R).map Rat.cast = (Rᵀ.map Rat.cast * yM μ ℂ).submatrix (fun p => (p.1.1, p.2.1)) id := by
    ext; simp [ssAdj, mul_apply]
  have h := (Hom.transpose hR).1.map_ratCast.mulVec_mat (g.map (algebraMap ℝ ℂ)) w
  rw [Rep.mat_kron, mat_wordRep, mat_wordRep, ← yM_frame hw, mulVec_mulVec] at h
  exact e ▸ funext fun p => congrFun h (p.1.1, p.2.1)

/-- Remark 20.3 for the norm of the form `u ∘ R`. -/
private theorem normLe_of_frame (hg : gᴴ * H * g = 1) {u : SST μ → ℝ} {ρ : ℝ} (h : ∀ y ∈ V ν ℂ, ∀ y' ∈ V ν ℂ,
    ‖complexValue u (frame μ g *ᵥ R.map Rat.cast *ᵥ tensorOfTwo y y')‖ ≤ ρ * (len y * len y')) :
    NormLe (ssForm ν H) (formOf (ssR ℝ R) u) ρ := fun x x' => by
  obtain ⟨y, hy, e⟩ := exists_frame_eq hg (castVec (algebraMap ℝ ℂ) x)
  obtain ⟨y', hy', e'⟩ := exists_frame_eq hg (castVec (algebraMap ℝ ℂ) x')
  have := h y hy y' hy'
  rw [← ssR_frame hR hy hy', e, e'] at this
  rw [← hermitianProduct_ofReal, ← hermitianProduct_ofReal, ← e, ← e', herm_frame hg hy, herm_frame hg hy',
    Real.sqrt_sq (len_nonneg _), Real.sqrt_sq (len_nonneg _), mul_assoc, bilin_apply, formOf_apply, ← Real.norm_eq_abs,
    ← Complex.norm_real]
  convert this using 2
  simp [complexValue_apply, dotProduct, mulVec, tensorOfTwo_apply]

end Frame

variable {H : Matrix (Fin δ) (Fin δ) ℝ} (hH : H.PosDef)
include hR hH

/-- The proof of condition (iii) in Lemma 21.9, at a place with the metric `H`. -/
theorem exists_net : ∃ Z : Finset (SST μ → ℂ), ↑Z ⊆ unitFlags μ H ∧ Z.card ≤ 4 * max (dimV ν) (dimV μ) ^ 2 ∧
    ∀ u : SST μ → ℝ, NormLe (ssForm ν H) (formOf (ssR ℝ R) u)
      (nucNorm (sigmaOf ℂ R) * dimV μ / dimV ν * supFun Z u) := by
  obtain ⟨g, hg, -⟩ := exists_frame hH
  obtain ⟨𝒩, -, h₁, h₂⟩ := exists_finset_unitary hR
  refine ⟨𝒩.image fun κ => ssVal μ (g.map (algebraMap ℝ ℂ) * κ.1), fun p hp => ?_, Finset.card_image_le.trans h₁,
    fun u => normLe_of_frame hR hg fun y hy y' hy' => ?_⟩
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hp
    exact (mem_unitFlags_iff hg).2 ⟨1, norm_one, κ, κ.2, (one_smul ..).symm⟩
  · rw [complexValue_apply, dotProduct_mulVec, mul_div_assoc, mul_comm (nucNorm _)]
    refine h₂ _ _ (fun κ hκ => ?_) y hy y' hy'
    rw [← dotProduct_mulVec, frame_wordVal]
    exact le_supFun (Finset.finite_toSet _).isCompact u (Finset.mem_image_of_mem _ hκ)

/-- Step 3 of the proof of Proposition 21.13, for one map, at a place with the metric `H`. -/
theorem exists_pairs
    (value : ∀ γ f, (R.map Rat.cast *ᵥ f) ⬝ᵥ wordVal μ.len γ = f ⬝ᵥ (pairRep ν ν).mat γ *ᵥ sigmaOf ℂ R) :
    ∃ Z : Finset ((SST ν → ℂ) × (SST ν → ℂ)),
    Z.card ≤ 4 * max (dimV ν) (dimV μ) ^ 2 * dimV ν ∧
    (∀ z ∈ Z, hermitianProduct (ssForm ν H) z.1 = 1 ∧ hermitianProduct (ssForm ν H) z.2 = 1) ∧
    ∀ (X : Matrix (SST ν) (SST ν) ℝ) (b : ℝ), 0 ≤ b → (∀ z ∈ Z, ‖complexBilin X z.1 z.2‖ ≤ b) →
      NormLe (ssForm ν H) (formOf (ssR ℝ R) (ssComp R X)) ((Matrix.ofPairs (sigmaOf ℂ R)).rank * dimV μ / dimV ν *
        b) := by
  obtain ⟨g, hg, -⟩ := exists_frame hH
  obtain ⟨Z, h₁, h₂, h₃⟩ := exists_finset_pairs hR value
  refine ⟨Z.image fun z => (frame ν g *ᵥ z.1, frame ν g *ᵥ z.2), Finset.card_image_le.trans h₁,
    Finset.forall_mem_image.2 fun z hz => ?_, fun X b hb hX => normLe_of_frame hR hg fun y hy y' hy' => ?_⟩
  · obtain ⟨a, a', c, c'⟩ := h₂ z hz
    simp [herm_frame hg a, herm_frame hg a', c, c']
  have := h₃ ((fun p => (X p.1 p.2 : ℂ)) ᵥ* (frame ν g ⊗ₖ frame ν g)) b hb (fun z hz => ?_) y hy y' hy'
  · rw [smul_dotProduct, ← vecMul_transpose, ← dotProduct_mulVec, ← dotProduct_mulVec, ← transpose_map,
      ← ssAdj_frame hR (extQ_VW.le (Hom.mulVec_mem hR _)), dotProduct_mulVec, ← smul_dotProduct] at this
    refine (le_of_eq ?_).trans (this.trans_eq (by ring))
    exact congrArg (‖· ⬝ᵥ _‖) (ssComp_map Complex.ofRealHom R X).symm
  · rw [← dotProduct_mulVec, kronecker_mulVec_tensorOfTwo, dotProduct_comm, tensorOfTwo_dotProduct_eq]
    exact (hX _ (Finset.mem_image_of_mem _ hz) :)

end QL.Square

/-! ## Filtered spaces of forms on the lattices `L_ν` (Lemma 21.9) -/

namespace QL.Square

open Matrix
open scoped Kronecker

variable {δ : ℕ} {ν : Shape δ} {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ} {E : Type} [Field E]
  [NumberField E] (U : LatData E (Fin δ)) (R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ)
  (ϖ : 𝒜 → Matrix (SST ν × SST ν) (SST ν × SST ν) E) (ε : 𝒜 → ℝ)

/-- `B = L_ν ⊗ L_ν`. -/
noncomputable abbrev sqLat (ν : Shape δ) : HermitianLattice E (SST ν × SST ν) := (U.weyl ν).lat.tensor (U.weyl ν).lat

/-- PAPER. Proof of Lemma 21.9: projections `ϖ_α` exist, as `B_(≤ α)` is saturated in `B`. -/
theorem exists_isProj : ∃ ϖ, IsProj U R ϖ := by
  choose ϖ h h' using fun α => ((sqLat U ν).saturatedCut (ssFil E R α)).exists_proj
  exact ⟨ϖ, h, fun α x hx => h' α x (Submodule.subset_span hx)⟩

variable {R ϖ ε}

omit [LinearOrder 𝒜] in
theorem comp_filteredAll (α : 𝒜) (X) : (filteredAll U R ϖ ε).comp α X = ssComp (R α) X := (ssComp_eq_compMat ..).symm

omit [LinearOrder 𝒜] in
theorem comp_filteredSym {p : 𝒜 → Prop} (α : {α // p α}) (X) :
    (filteredSym U R ϖ ε p).comp α X = ssComp (R α) X := (ssComp_eq_compMat ..).symm

/-- The projections `ϖ_α` are the identity on `X_(≤ α)(E)`. -/
private theorem IsProj.mulVec_eq (hϖ : IsProj U R ϖ) {α : 𝒜} {x : SST ν × SST ν → E} (hx : x ∈ ssFil E R α) :
    ϖ α *ᵥ x = x := by
  refine Submodule.span_le (p := LinearMap.eqLocus (ϖ α).mulVecLin LinearMap.id) |>.2 (hϖ.fix α) ?_
  exact ((sqLat U ν).span_intersection _).ge ⟨HermitianLattice.mem_span _ _, hx⟩

variable [Fintype 𝒜] {π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℤ} (h : DecompHyp ν ν lam R π)
include h

/-- (20.3) in the coordinates `x_Q`: `R_α` maps `B_(≤ α)` to `L_λ(α)`. -/
theorem ssR_mulVec_mem (α : 𝒜) {x : SST ν × SST ν → E} (hx : x ∈ (sqLat U ν).intersection (ssFil E R α)) :
    ssR E (R α) *ᵥ x ∈ (U.weyl (lam α)).lat.carrierModule := by
  have hy : (yM ν E ⊗ₖ yM ν E) *ᵥ x ∈ filLE (extQ E (VV ν ν ℚ)) R α := mem_filLE.2
    ⟨extQ_VV.ge (range_kronecker_yM.le ⟨x, rfl⟩), fun β hβ =>
      (ssMap_mulVec_eq_zero_iff (h.hom β)).1 (mem_ssFil.1 hx.2 β hβ)⟩
  have mem_tensor :
      (yM ν E ⊗ₖ yM ν E) *ᵥ x ∈ ((weylLattice ν U.lat).tensor (weylLattice ν U.lat)).carrierModule := by
    have hL : imageUnder (yM ν E) (U.weyl ν).lat.carrierModule ≤ (weylLattice ν U.lat).carrierModule := by
      rw [LatData.lat_weyl]
      exact Submodule.map_comap_le _ _
    exact tensorBy_mono hL hL ((tensorSpan_imageUnder ..).ge ⟨x, hx.1, rfl⟩)
  rw [LatData.lat_weyl]
  change yM _ E *ᵥ _ ∈ (weylLattice (lam α) U.lat).carrierModule
  rw [mulVec_mulVec, yM_mul_ssMap_map (h.hom α), ← mulVec_mulVec]
  exact (h.isWeylFil.integral (((carries_word _).kron (carries_word _)).mem_iff h.isWeylFil.reindex) α
    ⟨⟨(tensor_weylLattice.le mem_tensor).1, hy.1⟩, (extQ_filLE ..).ge hy⟩).1

private theorem isIntegral_formOf (hϖ : IsProj U R ϖ) {α : 𝒜} {χ : SST (lam α) → E}
    (hχ : χ ∈ dualModule (U.weyl (lam α)).lat.carrierModule) :
    (U.weyl ν).lat.HasIntegralValues (formOf (ssR E (R α) * ϖ α) χ) :=
  fun x hx y hy => by
    rw [formOf_apply, ← mulVec_mulVec]
    exact hχ _ (ssR_mulVec_mem U h α (hϖ.maps α _ (mem_tensorBy hx hy)))

omit [NumberField E] [Fintype 𝒜] in
/-- Proof of Lemma 21.9, (iii), with the chosen sets. -/
theorem net_spec (α : 𝒜) (v : Place E) : ↑(net (R α) (U.T.map v)) ⊆ unitFlags (lam α) (U.T.map v) ∧
    (net (R α) (U.T.map v)).card ≤ 4 * max (dimV ν) (dimV (lam α)) ^ 2 ∧
    ∀ u, NormLe (ssForm ν (U.T.map v)) (formOf (ssR ℝ (R α)) u)
      (nucNorm (sigmaOf ℂ (R α)) * dimV (lam α) / dimV ν * supFun (net (R α) (U.T.map v)) u) := by
  have ex : ∃ Z, IsNet (R α) (U.T.map v) Z := exists_net (h.hom α) (U.pos v)
  rw [net, dite_eq_left ex]
  exact ex.choose_spec

omit [NumberField E] [Fintype 𝒜] in
/-- Proof of Lemma 21.9, (iii): the number of elements. -/
private theorem card_net_le (α : 𝒜) (v : Place E) :
    (net (R α) (U.T.map v)).card ≤ 4 * max (dimV ν) (dimV (lam α)) ^ 2 := (net_spec U h α v).2.1

omit [NumberField E] [Fintype 𝒜] in
private theorem pos_of_le {α : 𝒜} {e : ℝ} (he : nucNorm (sigmaOf ℂ (R α)) * dimV (lam α) / dimV ν ≤ e) : 0 < e := by
  have h₁ := nucNorm_eq_sum (sigmaOf ℂ (R α))
  have h₂ := (tensor_norms (sigmaOf ℂ (R α))).2
  have h₃ : (0 : ℝ) < pieceNorm R α := Rat.cast_pos.2 (h.pieceNorm_pos α)
  have h₄ : 0 < (Matrix.ofPairs (sigmaOf ℂ (R α))).rank := Nat.pos_of_ne_zero fun h0 => by
    rw [← homInner_eq_len_sq, h0] at h₂
    exact h₃.not_ge (by simpa using! h₂)
  have : 0 < nucNorm (sigmaOf ℂ (R α)) :=
    h₁ ▸ Finset.sum_pos (fun i _ => sing_pos_iff.2 i.2) ⟨⟨0, h₄⟩, Finset.mem_univ _⟩
  exact lt_of_lt_of_le (by positivity) he

omit [Fintype 𝒜] in
private theorem normLe_formOf {α : 𝒜} {e : ℝ} (he : nucNorm (sigmaOf ℂ (R α)) * dimV (lam α) / dimV ν ≤ e)
    (v : Place E) (u : SST (lam α) → ℝ) : NormLe ((U.weyl ν).lat.metric.gram v) (liftAt (formOf (ssR E (R α))) v u)
      (e * supFun (net (R α) (U.T.map v)) u) := by
  rw [(U.weyl ν).over v, LatData.weyl_T, ← ssForm_map,
    liftAt_eq (L := formOf (ssR ℝ (R α))) fun w => by rw [formOf_map, ssR_map]; rfl]
  exact ((net_spec U h α v).2.2 _).mono (mul_le_mul_of_nonneg_right he (supFun_nonneg _ _))

private theorem comp_total_all (u α) : (filteredAll U R ϖ ε).comp α ((filteredAll U R ϖ ε).total u) = u α := by
  rw [comp_filteredAll, Filtered.total_apply]
  exact ssComp_sum h Function.injective_id u α

private theorem total_ssComp_all (X : Matrix (SST ν) (SST ν) E) :
    (filteredAll U R ϖ ε).total (fun α => ssComp (R α) X) = X :=
  (Filtered.total_apply _).trans (sum_formOf_ssComp h X)

/-- Proof of Lemma 21.9 (a). -/
private theorem valid_filteredAll (hϖ : IsProj U R ϖ)
    (hε : ∀ α, nucNorm (sigmaOf ℂ (R α)) * dimV (lam α) / dimV ν ≤ ε α) :
    (filteredAll U R ϖ ε).Valid (U.weyl ν).lat := by
  have theta_eq_two_lift {α β} (hβ : β ≤ α) (u) : ssComp (R β) ((filteredAll U R ϖ ε).theta α u) =
      ssComp (R β) ((2 : E) • formOf (ssR E (R α)) u) := by
    refine sub_eq_zero.1 ((map_sub ..).symm.trans ((vanish_iff h α _).1 (fun x hx => ?_) β hβ))
    change flat ((2 : E) • formOf _ u - _) ⬝ᵥ x = 0
    rw [map_sub, map_smul, map_smul, sub_dotProduct, smul_dotProduct, smul_dotProduct, flat_formOf, flat_formOf,
      ← mulVec_mulVec, hϖ.mulVec_eq U hx, sub_self]
  refine ⟨fun _ => ⟨ssTop _⟩, comp_total_all U h, le_antisymm (fun _ _ => nofun) fun X _ => ⟨_, total_ssComp_all U h X⟩,
    fun α u u' e => ?_, fun α => pos_of_le h (hε α), fun α χ hχ x hx y hy => ?_,
    fun α u => Filtered.mem_on.2 ⟨nofun, fun β hβ => ?_⟩, fun α v => (net_spec U h α v).1,
    fun α => normLe_formOf U h (hε α)⟩
  · exact smul_right_injective _ (two_ne_zero' E) <| by
      simpa only [theta_eq_two_lift le_rfl, map_smul, ssComp_formOf h] using congrArg (ssComp (R α)) e
  · change IsIntegral ℤ (x ⬝ᵥ ((2 : E) • formOf _ χ) *ᵥ y)
    rw [two_smul, add_mulVec, dotProduct_add]
    exact (isIntegral_formOf U h hϖ hχ x hx y hy).add (isIntegral_formOf U h hϖ hχ x hx y hy)
  · rw [comp_filteredAll, map_sub, theta_eq_two_lift (not_lt.1 hβ), sub_eq_zero]
    rfl

variable {p : 𝒜 → Prop} [DecidablePred p] (hn : ∀ α, ¬p α → (R α).submatrix id Prod.swap = -R α)

private theorem comp_total_sym (u α) : (filteredSym U R ϖ ε p).comp α ((filteredSym U R ϖ ε p).total u) = u α := by
  rw [comp_filteredSym, Filtered.total_apply]
  exact ssComp_sum h Subtype.val_injective u α

include hn in
private theorem total_ssComp_sym {X : Matrix (SST ν) (SST ν) E} (hX : X.IsSymm) :
    (filteredSym U R ϖ ε p).total (fun α => ssComp (R α) X) = X := by
  refine (Filtered.total_apply _).trans (Eq.trans ?_ (sum_formOf_ssComp h X))
  rw [← Fintype.sum_subtype_add_sum_subtype p, Fintype.sum_eq_zero (α := {α // ¬p α}) _ fun α => by
    rw [ssComp_eq_zero_of_isSymm hn α.2 hX, map_zero], add_zero]
  rfl

/-- Proof of Lemma 21.9 (b). -/
private theorem valid_filteredSym (hp : ∀ α, p α → (R α).submatrix id Prod.swap = R α)
    (hn : ∀ α, ¬p α → (R α).submatrix id Prod.swap = -R α) (hϖ : IsProj U R ϖ)
    (hε : ∀ α, p α → nucNorm (sigmaOf ℂ (R α)) * dimV (lam α) / dimV ν ≤ ε α) :
    (filteredSym U R ϖ ε p).Valid (U.weyl ν).lat := by
  have e (α u) : (filteredSym U R ϖ ε p).theta α u =
    formOf (ssR E (R α) * ϖ α) u + (formOf (ssR E (R α) * ϖ α) u)ᵀ := rfl
  have theta_eq_two_lift {α β : {α // p α}} (hβ : β ≤ α) (u) : ssComp (R β) ((filteredSym U R ϖ ε p).theta α u) =
      ssComp (R β) ((2 : E) • formOf (ssR E (R α)) u) := by
    refine sub_eq_zero.1 ((map_sub ..).symm.trans ((vanish_iff h α _).1 (fun x hx => ?_) β hβ))
    have swap_mem := swap_mem_ssFil h hp hn hx
    have lift_symm := isSymm_formOf hp α.2 u
    rw [e, two_smul, map_sub, map_add, map_add, sub_dotProduct, add_dotProduct, add_dotProduct, flat_transpose,
      flat_formOf, flat_formOf, ← mulVec_mulVec, ← mulVec_mulVec, hϖ.mulVec_eq U hx, hϖ.mulVec_eq U swap_mem,
      ← flat_formOf, ← flat_formOf, ← flat_transpose, lift_symm.eq, sub_self]
  have symm (α : {α // p α}) (u) : (filteredSym U R ϖ ε p).lift α u ∈ (filteredSym U R ϖ ε p).space :=
    fun _ => isSymm_formOf hp α.2 u
  refine ⟨fun _ => ⟨ssTop _⟩, comp_total_sym U h, le_antisymm ?_ fun X hX => ⟨_, total_ssComp_sym U h hn (hX rfl)⟩,
    fun α u u' e => ?_, fun α => pos_of_le h (hε α α.2), fun α χ hχ x hx y hy => ?_, fun α u => ?_,
    fun α v => (net_spec U h α v).1, fun α => normLe_formOf U h (hε α α.2)⟩
  · rintro _ ⟨u, rfl⟩
    rw [Filtered.total_apply]
    exact sum_mem fun α _ => symm α _
  · exact smul_right_injective _ (two_ne_zero' E) <| by
      simpa only [theta_eq_two_lift le_rfl, map_smul, ssComp_formOf h] using congrArg (ssComp (R α)) e
  · rw [e, add_mulVec, dotProduct_add, dotProduct_mulVec x _ᵀ, vecMul_transpose, dotProduct_comm _ y]
    exact (isIntegral_formOf U h hϖ hχ x hx y hy).add (isIntegral_formOf U h hϖ hχ y hy x hx)
  · have hs := sub_mem (show _ ∈ (filteredSym U R ϖ ε p).space from fun _ => e α u ▸ isSymm_add_transpose_self _)
      (Submodule.smul_mem _ (2 : E) (symm α u))
    refine Filtered.mem_on.2 ⟨hs, fun β hβ => ?_⟩
    rw [comp_filteredSym, map_sub, theta_eq_two_lift (not_lt.1 hβ), sub_eq_zero]
    rfl

omit h in
/-- PAPER. Lemma 21.9: `Π_α = |σ_α|²`, part (a), part (b), and the numbers of elements of the sets `Z_(α,v)`. The
interchange of the factors, applied before `R_α`, is `(R α).submatrix id Prod.swap`; `p` says that the sign is `+`. -/
theorem filtered_spaces {δ : ℕ} {ν : Shape δ} {𝒜 : Type} [Fintype 𝒜] [LinearOrder 𝒜] {lam : 𝒜 → Shape δ} {E : Type}
    [Field E] [NumberField E] (U : LatData E (Fin δ)) {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ}
    {π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℤ} (h : DecompHyp ν ν lam R π) :
    (∀ α, (pieceNorm R α : ℝ) = len (sigmaOf ℂ (R α)) ^ 2) ∧
    ∀ (ε : 𝒜 → ℝ) ϖ, (∀ α, nucNorm (sigmaOf ℂ (R α)) * dimV (lam α) / dimV ν ≤ ε α) → IsProj U R ϖ →
      ((filteredAll U R ϖ ε).Valid (U.weyl ν).lat ∧
        ∀ α v, ((filteredAll U R ϖ ε).Z α v).card ≤ 4 * max (dimV ν) (dimV (lam α)) ^ 2) ∧
      ((∀ α, (R α).submatrix id Prod.swap = R α ∨ (R α).submatrix id Prod.swap = -R α) →
        ∀ (p : 𝒜 → Prop) [DecidablePred p], (∀ α, p α ↔ (R α).submatrix id Prod.swap = R α) →
        let C := filteredSym U R ϖ ε p
        C.Valid (U.weyl ν).lat ∧ ∀ α v, (C.Z α v).card ≤ 4 * max (dimV ν) (dimV (lam α)) ^ 2) :=
  ⟨fun α => homInner_eq_len_sq (R α), fun _ _ hε hϖ => ⟨⟨valid_filteredAll U h hϖ hε, card_net_le U h⟩,
    fun sign _ _ plus => ⟨valid_filteredSym U h (fun α => (plus α).1)
      (fun α minus => (sign α).resolve_left (mt (plus α).2 minus)) hϖ fun α _ => hε α, fun α => card_net_le U h α.1⟩⟩⟩

end QL.Square

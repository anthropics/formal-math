/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Transfer.Embed
import QL.P03.Levels.Perturb
import QL.Algo.Draw.Gaussian.Cont
import QL.Algo.Draw.Klein.Rules
import QL.Text.Alg.Value.Compute
public import QLStatement.P03.Lemmas.Pairs
import QL.Num.Logs.Basic
import QL.LinAlg.Form.Rational
public import QL.Algo.Draw.Gaussian.Cdf
import QL.P02.Decoder.Poly
public import QL.P02.Probe.Coins

/-! # Paper 3, Theorem 16.3 and Appendix B.2: the inputs of `𝒯` in the two distinguishers, with random bits -/

public section

namespace QL.P03

open P02 Draw Euclid Matrix Real
open scoped InnerProductSpace

section
variable {n k k' q : ℕ}

/-- The basis `Y` of a lattice of full rank satisfies the hypothesis of Fact 1.5 (d) for the width `σ/√2`. -/
@[sign] structure Wide (Y : List (QVec n)) (σ : ℚ) : Prop where
  indep : Indep Y
  length : Y.length = n
  pos : 0 < σ
  le : maxGramSchmidtNorm (fam Y) * √(log (2 * n + 4) / π) ≤ σ / √2

theorem Wide.kleinOk {Y : List (QVec n)} {σ s : ℚ} (h : Wide Y σ) (le : σ ^ 2 / 2 ≤ s) (c : QVec n) :
    KleinOk Y s c := by
  have top : spanL Y = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h.indep.finrank_spanL, h.length, finrank_euclideanSpace_fin])
  refine ⟨h.indep, mem_spanQ.2 (top ▸ Submodule.mem_top), lt_of_lt_of_le (by positivity) le, ?_⟩
  rw [show (Y.length : ℝ) = n by rw [h.length]]
  exact h.le.trans (by logs [h.pos])

/-- The overlattice `O` of `B ℤ^n` is given by the basis `Y` and the function `lab`; the conditions on `σ`, `χ`,
`ε₁`. -/
structure OverBy (B : QMat n) (O : Over (latM (matR B)) k q) (Y : List (QVec n)) (lab : QVec n → Fin k' → ZMod q)
    (σ χ : ℚ) (ε₁ : ℝ) : Prop where
  det : IsUnit B.det
  wide : Wide Y σ
  lat : O.Y = latL Y
  rank : O.k' = k'
  lab : ∀ z (hz : toSpace z ∈ O.Y) i, O.lab ⟨_, hz⟩ i = lab z (i.cast rank)
  χ_pos : 0 < χ
  χ_le : χ ≤ 1
  ε_pos : 0 < ε₁
  ε_le : ε₁ ≤ 1 / 2
  smooth : 2 * smoothingParameter ε₁ O.Y ≤ σ

/-- The number `p` suffices for a lattice with the basis `B₁` and the width `τ`. -/
structure Prec {n₁ : ℕ} (B₁ : QMat n₁) (τ : ℝ) (k m p₀ p : ℕ) (ε₁ : ℝ) : Prop where
  eight : 8 ≤ p
  cell : 2 ^ n₁ * (2⁻¹ ^ p * ∑ j, ‖toSpace (B₁.col j)‖) / τ ≤ ε₁ / 10
  digits : 1000 * m * (n₁ + k + p) * 2 ^ p₀ * 2⁻¹ ^ p ≤ ε₁

private theorem sum_norm_col_le {n₁ : ℕ} (B₁ : QMat n₁) :
    ∑ j, ‖toSpace (B₁.col j)‖ ≤ n₁ * (2 ^ leafCount B₁) ^ 2 := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => Common.norm_col_le_leafCount B₁ j).trans_eq ?_
  rw [Finset.card_fin, nsmul_eq_mul, pow_mul']

/-- The basis of `Λ(x)` is short if `x` has coefficients of absolute value at most `1` in the dual basis. -/
theorem sum_norm_col_lamBasis_le {B : QMat n} {σ χ : ℚ} {x : QVec n} (hσ : 0 < σ) (hχ : 0 < χ)
    (hx : ∀ j, |x ⬝ᵥ B.col j| ≤ 1) :
    ∑ j, ‖toSpace ((lamBasis B σ χ x).col j)‖ ≤ (∑ j, ‖toSpace (B.col j)‖) / σ + (n + 1) / χ := by
  have split (v : Vec (Fin (n + 1))) : ‖v‖ ≤ ‖(toExt n v).fst‖ + |v (.last n)| := by
    rw [← (toExt n).norm_map, WithLp.prod_norm_eq_of_L2, toExt_snd, Real.norm_eq_abs]
    exact sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (toExt n v).fst, abs_nonneg (v (.last n))]⟩
  have first (j : Fin n) : ‖toSpace ((lamBasis B σ χ x).col j.castSucc)‖ ≤ ‖toSpace (B.col j)‖ / σ + 1 / χ := by
    have fst : (toExt n (toSpace ((lamBasis B σ χ x).col j.castSucc))).fst = (σ : ℝ)⁻¹ • toSpace (B.col j) := by
      ext i
      simp [lamBasis, Fin.init, div_eq_inv_mul]
    have snd : (lamBasis B σ χ x).col j.castSucc (.last n) = -(x ⬝ᵥ B.col j) / χ := by simp [lamBasis, dotProduct]
    have coefficient : |((x ⬝ᵥ B.col j : ℚ) : ℝ)| ≤ 1 := mod_cast hx j
    grw [split, fst, castPoint_apply, eq_ratCast, snd, norm_smul, Rat.cast_div, Rat.cast_neg, abs_div, abs_neg,
      coefficient, Real.norm_of_nonneg (by positivity), abs_of_pos (a := (χ : ℝ)) (by positivity), inv_mul_eq_div]
  have last : ‖toSpace ((lamBasis B σ χ x).col (.last n))‖ ≤ 1 / χ := by
    have fst : (toExt n (toSpace ((lamBasis B σ χ x).col (.last n)))).fst = 0 := by
      ext i
      simp [lamBasis, Fin.init]
    grw [split, fst]
    simp [lamBasis, abs_of_pos (Rat.cast_pos (K := ℝ).2 hχ)]
  grw [Fin.sum_univ_castSucc, Finset.sum_le_sum fun j _ => first j, last, Finset.sum_add_distrib, ← Finset.sum_div]
  simp [add_mul, add_assoc, div_eq_mul_inv]

/-- All numbers that occur are at most `x = 2^u`, and `p = 8 u`. -/
theorem prec_gridPrec {n₁ : ℕ} {B : QMat n} {B₁ : QMat n₁} {σ α ε₁ : ℚ} {τ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hε : 0 < ε₁)
    (rank : n₁ ≤ n + 1)
    (cols : (∑ j, ‖toSpace (B₁.col j)‖) / τ ≤ 2 * ((∑ j, ‖toSpace (B.col j)‖) / σ + (n + 1) / α))
    (k m p₀ : ℕ) : Prec B₁ τ k m p₀ (gridPrec B σ α ε₁ k m p₀) ε₁ := by
  have size : leafCount (B, σ, α, ε₁) = leafCount B + (leafCount σ + (leafCount α + leafCount ε₁)) := rfl
  have dim : n ≤ leafCount B := dim_le_leafCount B.row
  rw [gridPrec]
  generalize hu : p₀ + k.size + m.size + leafCount (B, σ, α, ε₁) + 10 = u
  have le_pow {a j : ℕ} (h : a < 2 ^ j) (h' : j ≤ u) : a ≤ 2 ^ u := h.le.trans (Nat.pow_le_pow_right two_pos h')
  have n_le : (n + 1 : ℝ) ≤ 2 ^ u := mod_cast le_pow (n + 1).lt_two_pow_self (by omega)
  have sum_le : n₁ + k + 8 * u ≤ 10 * 2 ^ u := by
    linarith [le_pow k.lt_size_self (by omega), le_pow u.lt_two_pow_self le_rfl, show n₁ ≤ u by omega]
  have m_le := le_pow m.lt_size_self (by omega)
  have ε_le : (ε₁ : ℝ)⁻¹ ≤ 2 ^ u := inv_le_two_pow_of_leafCount hε (by omega)
  have cols_le : (∑ j, ‖toSpace (B₁.col j)‖) / τ ≤ 2 * (2 ^ u * (2 ^ u) ^ 2 * 2 ^ u + 2 ^ u * 2 ^ u) := by
    grw [cols, div_eq_mul_inv, div_eq_mul_inv, inv_le_two_pow_of_leafCount (b := u) hσ (by omega),
      inv_le_two_pow_of_leafCount (b := u) hα (by omega), sum_norm_col_le, n_le, (lt_add_one (n : ℝ)).le.trans n_le,
      pow_le_pow_right₀ one_le_two (show leafCount B ≤ u by omega)]
  obtain ⟨ten_le, n₁_le, p₀_le⟩ : 10 ≤ u ∧ n₁ ≤ u ∧ p₀ ≤ u := by omega
  clear cols size hu
  refine ⟨by omega, ?_, by logs⟩
  grw [mul_div_assoc, mul_div_assoc, cols_le]
  logs

theorem toExt_matJ (ub : QVec n) (c : Vec (Fin n)) :
    toExt n (WithLp.toLp 2 (matR (matJ ub) *ᵥ c.ofLp)) = mapJ (toSpace ub) c := by
  refine WithLp.ofLp_injective 2 (Prod.ext ((toExt_fst _).trans ?_) ((toExt_snd _).trans ?_))
  · ext i
    simp [Fin.init, mulVec, dotProduct, mapJ_apply]
  · simp [mulVec, dotProduct, mapJ_apply, PiLp.inner_apply, toSpace, mul_comm]

/-- `sigmaQ` is the matrix of `Σ'`. -/
theorem inner_sigma'_toExt (ub : QVec n) (g : Vec (Fin (n + 1))) :
    ⟪sigma' (toSpace ub) (toExt n g), toExt n g⟫_ℝ = quad (matR (sigmaQ ub)) g.ofLp := by
  have adjoint : LinearMap.adjoint (mapJ (toSpace ub)) (toExt n g) = WithLp.toLp 2 (g.ofLp ᵥ* matR (matJ ub)) :=
    ext_inner_left ℝ fun v => by
      rw [LinearMap.adjoint_inner_right, ← toExt_matJ, LinearIsometryEquiv.inner_map_map,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_mulVec]
  have entries : matR (sigmaQ ub) = 1 - diagonal (fun i : Fin (n + 1) => if i.1 < n then 1 / 2 else 0) -
      (1 / 4 : ℝ) • (matR (matJ ub) * (matR (matJ ub))ᵀ) := by
    ext i j
    simp [sigmaQ, one_apply, diagonal_apply, mul_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [inner_sigma', ← adjoint_mapJ, adjoint, entries, LinearIsometryEquiv.inner_map_map, quad_apply, sub_mulVec,
    sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec,
    dotProduct_mulVec _ (matR _), mulVec_transpose]
  simp only [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, Fin.sum_univ_castSucc, mulVec_diagonal, Fin.init, Finset.mul_sum, mul_left_comm, sq]

theorem norm_vecR_le_one {ub : QVec n} (h : P02.normSq ub ≤ 1) : ‖toSpace ub‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_vecR_sq]
  exact_mod_cast h

theorem posDef_sigmaQ {ub : QVec n} (h : P02.normSq ub ≤ 1) : (sigmaQ ub).PosDef := by
  refine Matrix.posDef_map_ratCast_iff.1 (posDef_iff_quad.2 ⟨?_, fun g hg => ?_⟩)
  · have gram : (matJ ub * (matJ ub)ᵀ)ᵀ = matJ ub * (matJ ub)ᵀ := by rw [transpose_mul, transpose_transpose]
    have symm : (sigmaQ ub).IsSymm := (isSymm_one.sub (isSymm_diagonal _)).sub (IsSymm.smul gram _)
    exact symm.map _
  · rw [← inner_sigma'_toExt ub (WithLp.toLp 2 g)]
    exact inner_sigma'_pos (norm_vecR_le_one h) (by simpa using hg)

end

/-! ## The data of the sampler -/

/-- The values that `withDrawData` records. -/
noncomputable abbrev drawData {n : ℕ} (Y : List (QVec n)) (σ : ℚ) : DrawData Y :=
  ((gramL Y)⁻¹, Klein.ortho (gramL Y) (σ ^ 2))

theorem coords_zero {n : ℕ} (Y : List (QVec n)) : coords Y 0 = 0 := by simp [coords, Common.coords]

theorem ortho_half {r : ℕ} (G : QMat r) (s : ℚ) :
    (fun i => (Klein.ortho G s).1 i / 2, (Klein.ortho G s).2) = Klein.ortho G (s / 2) :=
  Prod.ext (funext fun _ => div_right_comm ..) rfl

/-! ## Running times -/

variable {Γ : Ctx} {n k k' m q p₀ p : Γ.ι → ℕ} {B : ∀ i, QMat (n i)} {Y : ∀ i, List (QVec (n i))} {σ χ : Γ.ι → ℚ}
  {lab : ∀ i, QVec (n i) → Fin (k' i) → ZMod (q i)} {x : ∀ i, QVec (n i)}

@[poly] theorem poly_gridPrec {α ε₁ : Γ.ι → ℚ} (hB : Poly Γ B) (hσ : Poly Γ σ) (hα : Poly Γ α) (hε : Poly Γ ε₁)
    (hk : Poly Γ k) (hm : Poly Γ m) (hp : PolyU Γ p₀) :
    PolyU Γ fun i => gridPrec (B i) (σ i) (α i) (ε₁ i) (k i) (m i) (p₀ i) := by
  unfold gridPrec
  poly

/-- The data of the two distinguishers are computed. -/
structure PairData (Γ : Ctx) {n k' q : Γ.ι → ℕ} (k m p₀ p : Γ.ι → ℕ) (B : ∀ i, QMat (n i)) (Y : ∀ i, List (QVec (n i)))
    (lab : ∀ i, QVec (n i) → Fin (k' i) → ZMod (q i)) (σ χ : Γ.ι → ℚ) (x : ∀ i, QVec (n i)) : Prop where
  hk : PolyU Γ k
  hk' : PolyU Γ k'
  hm : PolyU Γ m
  hq : Poly Γ q
  hp₀ : PolyU Γ p₀
  hp : PolyU Γ p
  hB : Poly Γ B
  hY : Poly Γ Y
  hlab : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → ∀ z : ∀ j, QVec (n (φ j)),
    Poly Δ (fun j => coords (Y (φ j)) (z j)) → Poly Δ fun j => lab (φ j) (z j)
  hσ : Poly Γ σ
  hχ : Poly Γ χ
  hx : Poly Γ x
  wide : ∀ i, Wide (Y i) (σ i)

private derive_poly unifVec as Brisk ⊤

@[poly]
private theorem brisk_hybQ {t₁ t₂ t₃ : ∀ i, Alg coinSig (PairQ (k' i) (q i))} (hk : PolyU Γ k) (hk' : PolyU Γ k')
    (hm : PolyU Γ m) (hq : Poly Γ q) (hp₀ : PolyU Γ p₀) (hp : PolyU Γ p) (h₁ : Brisk Γ (fun _ => ⊤) t₁)
    (h₂ : Brisk Γ (fun _ => ⊤) t₂) (h₃ : Brisk Γ (fun _ => ⊤) t₃) :
    Brisk Γ (fun _ => ⊤) fun i => hybQ (k i) (m i) (p₀ i) (p i) (t₁ i) (t₂ i) (t₃ i) := by
  poly [hybQ, rerandQ, rerandCoins, truncQ, Rerand.of]

@[poly]
private theorem brisk_cellPt (hB : Poly Γ B) (hp : PolyU Γ p) {y : ∀ i, Grid (p i) (n i)} (hy : Poly Γ y) :
    Brisk Γ (fun _ => ⊤) fun i => cellPt (B i) (p i) (y i) := by
  have hn := hB.enum_of_matrix.un
  have digits := swift_bits hp
  poly [cellPt]

variable (h : PairData Γ k m p₀ p B Y lab σ χ x)
include h

private theorem PairData.le {Δ : Ctx} {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) :
    PairData Δ (fun j => k (φ j)) (fun j => m (φ j)) (fun j => p₀ (φ j)) (fun j => p (φ j)) (fun j => B (φ j))
      (fun j => Y (φ j)) (fun j => lab (φ j)) (fun j => σ (φ j)) (fun j => χ (φ j)) fun j => x (φ j) :=
  ⟨h.hk.le le, h.hk'.le le, h.hm.le le, h.hq.le le, h.hp₀.le le, h.hp.le le, h.hB.le le, h.hY.le le,
    fun le' => h.hlab (le'.trans le), h.hσ.le le, h.hχ.le le, h.hx.le le, fun j => h.wide (φ j)⟩

section
variable (gram : Poly Γ fun i => gramL (Y i)) (data : Poly Γ fun i => drawData (Y i) (σ i))
include data

private theorem PairData.poly_coords {z : ∀ i, QVec (n i)} (hz : Poly Γ z) : Poly Γ fun i => coords (Y i) (z i) := by
  have hY := h.hY
  have hn := h.hB.enum_of_matrix.un
  have inverse : Poly Γ fun i => (gramL (Y i))⁻¹ := data.fst
  exact show Poly Γ fun i => (gramL (Y i))⁻¹ *ᵥ (rowsOf (Y i) *ᵥ z i) by poly

private theorem PairData.poly_lab {z : ∀ i, QVec (n i)} (hz : Poly Γ z) : Poly Γ fun i => lab i (z i) :=
  h.hlab .refl z (h.poly_coords data hz)

include gram

private theorem PairData.brisk_pairQ {u : ∀ i, QVec (n i)} (hu : Poly Γ u) :
    Brisk Γ (fun _ => ⊤) fun i => pairQ (Y i) (lab i) (χ i) (p i) (drawData (Y i) (σ i)) (u i) := by
  have ⟨_, _, _, _, _, hp, hB, hY, _, hσ, hχ, _, _⟩ := h
  have hn := hB.enum_of_matrix
  have center : Poly Γ fun i => coords (Y i) 0 := (poly_zero gram.enum_of_matrix.un).congr fun _ => (coords_zero _).symm
  have point := swift_kleinOn hn.un hY (sq := fun i => σ i ^ 2) (c := fun _ => 0) (by poly) (by poly) hp
    (fun i => (h.wide i).kleinOk (half_le_self (sq_nonneg _)) _) gram center data.snd
  simp only [coords_zero] at point
  have label : Poly (Γ.all fun i => QVec (n i)) fun z => lab z.1 z.2.1 :=
    (h.le Ctx.Le.refl.ext).poly_lab data.weaken .var
  have noise := swift_cont hp
  poly [pairQ, noisyQ]

private theorem PairData.brisk_pairAtQ {u : ∀ i, QVec (n i)} {G : ∀ i, QVec (n i + 1)} (hu : Poly Γ u) (hG : Poly Γ G) :
    Brisk Γ (fun _ => ⊤) fun i => pairAtQ (Y i) (lab i) (σ i) (χ i) (p i) (drawData (Y i) (σ i)) (u i) (G i) := by
  have ⟨_, _, _, _, _, hp, hB, hY, _, hσ, hχ, _, _⟩ := h
  have hn := hB.enum_of_matrix.un
  have hc : Poly Γ fun i => -(σ i • Fin.init (G i) : QVec (n i)) := by poly
  have halves : Poly Γ fun i => Klein.ortho (gramL (Y i)) (σ i ^ 2 / 2) := by
    have squares : Poly Γ fun i => (Klein.ortho (gramL (Y i)) (σ i ^ 2)).1 := data.snd.fst
    have halved : Poly Γ fun i l => (Klein.ortho (gramL (Y i)) (σ i ^ 2)).1 l / 2 :=
      .lam gram.enum_of_matrix ((squares.weaken.app .var).rat_div (.const 2))
    exact (halved.mk data.snd.snd).congr fun _ => ortho_half ..
  have label : Poly (Γ.all fun i => QVec (n i)) fun z => lab z.1 z.2.1 :=
    (h.le Ctx.Le.refl.ext).poly_lab data.weaken .var
  unfold pairAtQ
  simp only [ortho_half]
  refine Feas.step_share (h.poly_coords data hc) fun center => .bind (swift_kleinOn hn.weaken hY.weaken
    (by poly) hc.weaken hp.weaken (fun i => (h.wide i.1).kleinOk le_rfl _) gram.weaken center halves.weaken) ?_
  poly

end

/-- The data of the sampler are computed once, before the pairs. -/
private theorem PairData.brisk_withDrawData {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {rest : ∀ i, DrawData (Y i) → Alg coinSig (β i)}
    (hk : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → Poly Δ (fun j => gramL (Y (φ j))) →
      Poly Δ (fun j => drawData (Y (φ j)) (σ (φ j))) →
      Brisk Δ (fun _ => ⊤) fun j => rest (φ j) (drawData (Y (φ j)) (σ (φ j)))) :
    Brisk Γ (fun _ => ⊤) fun i => withDrawData (Y i) (σ i) (rest i) := by
  have hσ := h.hσ
  refine Feas.step_share (poly_gramL h.hY) fun gram => ?_
  refine Feas.step_share (.mk (by poly) (Klein.poly_ortho gram (fun i l => (gsSq_pos (h.wide i.1).indep.posDef l).ne')
    (by poly))) fun data => ?_
  exact hk Ctx.Le.refl.ext.ext gram.weaken data

theorem PairData.brisk_inEmb {y : ∀ i, Grid (p i) (n i + 1)} (hy : Poly Γ y) :
    Brisk Γ (fun _ => ⊤) fun i => inEmb (Y i) (lab i) (σ i) (χ i) (p i) (k i) (m i) (p₀ i) (B i) (x i) (y i) := by
  refine h.brisk_withDrawData fun {Δ φ} le gram data => ?_
  have g := h.le le
  have ⟨_, hk', _, hq, _, hp, hB, _, _, hσ, hχ, hx, _⟩ := g
  have hy := hy.le le
  have noise := swift_cont hp
  have digits := swift_bits hp
  have pair := (g.le (Δ := Δ.all fun j => QVec (n (φ j) + 1)) Ctx.Le.refl.ext).brisk_pairAtQ gram.weaken data.weaken
    hx.weaken .var
  exact brisk_hybQ g.hk hk' g.hm hq g.hp₀ hp (g.brisk_pairQ gram data hx) (by poly [chEmbQ]) (by poly [unifPairQ])

private theorem PairData.brisk_hybTorus (hu : ∀ i, P02.normSq (x i) ≤ 1) {y : ∀ i, Grid (p i) (n i)} (hy : Poly Γ y)
    {u : ∀ i, QVec (n i)} {ς : Γ.ι → ℚ} (point : Poly Γ u) (rate : Poly Γ ς) (gram : Poly Γ fun i => gramL (Y i))
    (data : Poly Γ fun i => drawData (Y i) (σ i)) : Brisk Γ (fun _ => ⊤) fun i => let d := drawData (Y i) (σ i)
      hybQ (k i) (m i) (p₀ i) (p i) (pairQ (Y i) (lab i) (χ i) (p i) d (u i))
        ((cellPt (B i) (p i) (y i)).bind (chTorusQ (Y i) (lab i) (σ i) (χ i) (p i) d (x i) (u i)))
        (sampleQ (k' i) (q i) (p i) (ς i)) := by
  have ⟨_, hk', _, _, _, hp, hB, _, _, hσ, hχ, hx, _⟩ := h
  have noise := swift_cont hp
  have finer := swift_cont (p := fun i => p i + Nat.clog 2 (n i + 1)) (by poly)
  have hM : Brisk Γ (fun _ => ⊤) fun i => cholText (S := coinSig) (sigmaQ (x i)) (p i) :=
    brisk_cholText (by poly) hp (by poly [sigmaQ]) fun i => posDef_sigmaQ (hu i)
  have pair := (h.le (Δ := Γ.all fun i => QVec (n i + 1)) Ctx.Le.refl.ext).brisk_pairAtQ gram.weaken data.weaken
    point.weaken .var
  exact brisk_hybQ h.hk hk' h.hm h.hq h.hp₀ hp (h.brisk_pairQ gram data point) (by poly [chTorusQ])
    (by poly [sampleQ, noisyQ])

theorem PairData.brisk_inTorus (hu : ∀ i, P02.normSq (x i) ≤ 1) {y : ∀ i, Grid (p i) (n i)} (hy : Poly Γ y) :
    Brisk Γ (fun _ => ⊤) fun i => inTorus (Y i) (lab i) (σ i) (χ i) (p i) (k i) (m i) (p₀ i) (B i) (x i) (y i) := by
  have ⟨_, _, _, _, _, hp, hB, _, _, hσ, hχ, hx, _⟩ := h
  refine Feas.step_share (by poly) fun point => Feas.step_share (by poly) fun rate => ?_
  exact (h.le Ctx.Le.refl.ext.ext).brisk_withDrawData fun le gram data =>
    ((h.le Ctx.Le.refl.ext.ext).le le).brisk_hybTorus (fun j => hu _) (hy.weaken.weaken.le le) (point.weaken.le le)
      (rate.le le) gram data

end QL.P03

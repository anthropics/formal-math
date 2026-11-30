/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QL.P01.Ball.Claims
public import QL.Algo.Draw.Lattice.Nested
import QL.Cited.GPV08.SampleD
public import QL.Cited.BLPRS13.Exact
import QL.Text.Alg.Law.Chance
import QL.Algo.Lattice.Routines
import QL.Lattice.Reduce.Gram.FullRank
import QL.Algo.Draw.Klein.Rules
public import QLStatement.P01.Side.PartOne
import QL.P01.LongCircuits.Bridge
import QL.Close.Short.FP
import QL.Analysis.Negligible.Basic
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Flag.Basic
import QL.Data.Matrix.Linear

/-! # Classical sampling and list decoding (Remark 1.6 (b), (c); Section 26.3; Limitations in the Overview)

`Λ = ℤ^m` with the Gram matrix `G`; an element `y` of `Λ♯` is given by the integers `b(y, e_i)`, and `D_{Λ♯,s,c}` is
`gaussInts G (s² • 1) c`. The algorithms toss fair coins; `Brisk` says that they take polynomially many steps. -/

public section

namespace QL.Part1

open Matrix Real Filter Draw Klein QL.Sampler
open Crypto (Negligible)

/-! ## A sampler for quadratic forms, applied to the basis of Lemma A.1 -/

section
variable {m : ℕ} {D : Matrix (Fin m) (Fin m) ℚ → (Fin m → ℚ) → Alg coinSig (Fin m → ℤ)}
  {G X B : Matrix (Fin m) (Fin m) ℤ} {c : Fin m → ℚ} {R sq : ℚ} {e : ℝ}

/-- The Gaussian in the coordinates of a basis `B` of `Λ♯`. -/
private theorem map_vecMul (hG : Matrix.PosDef G) (hB : IsUnit B.det) (pos : 0 < sq) :
    (gaussianLaw fun z : Fin m → ℤ => (quad (rowsGram (ratM G)⁻¹ B) fun j => shiftIn G c B j + z j : ℚ) / (sq : ℝ)).map
      (· ᵥ* B) = Ball.gaussInts G (sq • 1) c := by
  have pos' : (0 : ℝ) < sq := mod_cast pos
  have form : (realM G * (sq : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
    simpa using (posDef_realM hG).smul pos'
  have unit : IsUnit (ratM B).det := ((det_map_ne_zero Int.cast_injective).2 hB.ne_zero).isUnit
  let coords : (Fin m → ℤ) ≃ (Fin m → ℤ) := .ofBijective (· ᵥ* B)
    ⟨vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det B).2 hB), vecMul_surjective_iff_isUnit.2
      ((isUnit_iff_isUnit_det B).2 hB)⟩
  have scalar : (sq • 1 : Matrix (Fin m) (Fin m) ℚ).map Rat.cast = (sq : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    by_cases i = j <;> simp [one_apply, *]
  rw [Ball.gaussInts, scalar, map_ints_sharpLaw (posDef_realM hG) form, dualLaw, formLaw,
    ← gaussianLaw_map_equiv coords (gaussSummable_form form.inv _)]
  refine congrArg (PMF.map _ <| gaussianLaw ·) (funext fun z => ?_)
  have point : (fun j => shiftIn G c B j + z j) ᵥ* ratM B = ratV (z ᵥ* B) - ratM G *ᵥ c := by
    rw [castVec_vecMul, sub_eq_neg_add, ← vecMul_one (-_), ← nonsing_inv_mul _ unit, ← vecMul_vecMul, ← add_vecMul]
    rfl
  rw [rowsGram_eq, quad_mul_mul, point, ← eq_ratCast (Rat.castHom ℝ) (quad _ _), ← quad_map, ← inv_map_ringHom,
    mul_smul_comm, mul_one, Matrix.inv_smul_of_ne pos'.ne', map_smul, div_eq_inv_mul, map_sub, castVec_mulVec]
  rfl

private theorem dist_basis (G : Matrix (Fin m) (Fin m) ℚ) :
    (basisOfFullRankText G X : Alg coinSig _).Dist .fair (.pure (basisOfFullRank G X)) := by
  obtain ⟨N, reduce⟩ : ∃ N, (sizeRedText (rowsGram G (flagBasis X)) : Alg coinSig _).Always N :=
    ⟨_, .step_bind (.forEach fun _ _ => (Alg.Always.forEach fun _ _ => .step).map rfl)⟩
  obtain ⟨B, always⟩ : ∃ B, (basisOfFullRankText G X : Alg coinSig _).Always B := ⟨_, .step_bind (reduce.bind .step)⟩
  rw [← sure_basisOfFullRankText B ((always.dist .fair).out (by simp))]
  exact always.dist _

/-- The Gram-Schmidt norms of the basis are at most the norm of the full-rank set. -/
private theorem gsSq_basis_le (hG : Matrix.PosDef G) (hX : IsShortDual G X R) (i) :
    gsSq (rowsGram (ratM G)⁻¹ (basisOfFullRank (ratM G)⁻¹ X)) i ≤ R :=
  have given := posDef_rowsGram hG.map_intCast.inv hX.det_ne
  calc _ ≤ gsSq (rowsGram (ratM G)⁻¹ X) i := gsSq_basisOfFullRank_le hG.map_intCast.inv hX.det_ne i
    _ ≤ rowsGram (ratM G)⁻¹ X i i := gsSq_le_diag given i
    _ = dualSq G (X i) := rfl
    _ ≤ R := hX.short i

private theorem le_sqAt (hG : Matrix.PosDef G) (hX : IsShortDual G X R) {a : ℝ} (ha : 0 ≤ a) (wide : a * R ≤ sq) (i) :
    a ≤ sqAt (rowsGram (ratM G)⁻¹ (basisOfFullRank (ratM G)⁻¹ X)) sq i := by
  have basis := posDef_rowsGram hG.map_intCast.inv (isUnit_det_basisOfFullRank (ratM G)⁻¹ hX.det_ne).ne_zero
  rw [sqAt, Rat.cast_div, le_div_iff₀ (Rat.cast_pos.2 (gsSq_pos basis i))]
  exact (mul_le_mul_of_nonneg_left (Rat.cast_le.2 (gsSq_basis_le hG hX i)) ha).trans wide

/-- If `D` samples within `e` for every form with `s² / ‖b̃_i‖² ≥ a`, then `onDual D` does for `s² ≥ a R`. -/
private theorem close_onDual (hG : Matrix.PosDef G) (hX : IsShortDual G X R) (pos : 0 < sq) {a : ℝ} (ha : 0 ≤ a)
    (wide : a * R ≤ sq) (hD : ∀ H t, H.PosDef → (∀ i, a ≤ sqAt H sq i) → Alg.Close .fair (D H t)
      (gaussianLaw fun z : Fin m → ℤ => (quad H fun j => t j + z j : ℚ) / (sq : ℝ)) e) :
    Alg.Close .fair (onDual D G X c) (Ball.gaussInts G (sq • 1) c) e := by
  have unit := isUnit_det_basisOfFullRank (ratM G)⁻¹ hX.det_ne
  have near := ((hD _ (shiftIn G c (basisOfFullRank (ratM G)⁻¹ X))
    (posDef_rowsGram hG.map_intCast.inv unit.ne_zero) (le_sqAt hG hX ha wide)).map _).congr
    (map_vecMul (c := c) hG unit pos)
  refine Alg.Close.step ?_
  simpa using! (Alg.Close.of_dist (dist_basis _)).bind (κ := fun _ => Ball.gaussInts G (sq • 1) c) fun B out =>
    sure_basisOfFullRankText B out ▸ .step (.step near)

end

private theorem brisk_onDual {Γ : Ctx} {m : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    {c : ∀ i, Fin (m i) → ℚ} {R sq : Γ.ι → ℚ}
    {D : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ → (Fin (m i) → ℚ) → Alg coinSig (Fin (m i) → ℤ)} {a : Γ.ι → ℝ}
    (hG : Poly Γ G) (hX : Poly Γ X) (hc : Poly Γ c) (form : ∀ i, Matrix.PosDef (G i))
    (short : ∀ i, IsShortDual (G i) (X i) (R i)) (ha : ∀ i, 0 ≤ a i) (wide : ∀ i, a i * R i ≤ sq i)
    (hD : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → ∀ {H t}, Poly Δ H → Poly Δ t → (∀ p, (H p).PosDef) →
      (∀ p l, a (φ p) ≤ sqAt (H p) (sq (φ p)) l) → Brisk Δ (fun _ => ⊤) fun p => D (φ p) (H p) (t p)) :
    Brisk Γ (fun _ => ⊤) fun i => onDual (D i) (G i) (X i) (c i) := by
  refine Feas.step_share hG.matrix_intCast.matrix_inv fun inverse => ?_
  refine .bind
    (feas_basisOfFullRankText inverse hX.weaken (fun p => (form p.1).map_intCast.inv) fun p => (short p.1).det_ne)
    (Feas.step_share (by poly) fun gram => Feas.step_share (by poly [shiftIn]) fun shift => .bind
      (hD Ctx.Le.refl.ext.ext.ext.ext gram.weaken shift (fun p => ?_) fun p => ?_) (.step _ (by poly)))
  · rw [sure_basisOfFullRankText _ p.1.1.2.2]
    exact posDef_rowsGram (form _).map_intCast.inv (isUnit_det_basisOfFullRank _ (short _).det_ne).ne_zero
  · rw [sure_basisOfFullRankText _ p.1.1.2.2]
    exact le_sqAt (form _) (short _) (ha _) (wide _)

/-! ## Klein's sampler (Remark 1.6 (b)) -/

private theorem dist_kleinOnDual {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {c : Fin m → ℚ} {sq : ℚ} {a : ℝ}
    (hG : Matrix.PosDef G) (hX : IsShortDual G X ((12 * m) ^ 2)) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (large : log (2 * m + 4) / π ≤ a ^ 2) (wide : 12 * m * a ≤ √sq) : ∃ μ, (kleinOnDual G X c sq).Dist .fair μ ∧
      μ.totalVariation (Ball.gaussInts G (sq • 1) c) ≤ m * (10 * 2⁻¹ ^ m + 4.02 * exp (-(π * a ^ 2))) := by
  have pos : (0 : ℝ) < sq := sqrt_pos.1 (lt_of_lt_of_le (by positivity) wide)
  have wide_sq : a ^ 2 * ((12 * m) ^ 2 : ℚ) ≤ sq := by logs
  refine close_onDual hG hX (mod_cast pos) (sq_nonneg a) wide_sq fun H t form le => ?_
  refine ⟨_, dist_passAt fun _ _ => dist_integer _ _ _ _ _, neg_mul π _ ▸ Cryptography.GPV08.tv_choices
    (D := (integerLaw · · (hOf m (m + 8)) (repsOf m (m + 8)) (placesOf m (m + 8)))) form (mod_cast pos) ha
    (fun i => le_sqrt_of_sq_le (le i)) fun i c' => ?_⟩
  refine (tv_integerLaw hm (large.trans (le i)) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private theorem brisk_kleinOnDual {Γ : Ctx} {m : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    {c : ∀ i, Fin (m i) → ℚ} {sq : Γ.ι → ℚ} (hG : Poly Γ G) (hX : Poly Γ X) (hc : Poly Γ c) (hs : Poly Γ sq)
    (form : ∀ i, Matrix.PosDef (G i)) (short : ∀ i, IsShortDual (G i) (X i) ((12 * m i) ^ 2)) (nonneg : ∀ i, 0 ≤ sq i) :
    Brisk Γ (fun _ => ⊤) fun i => kleinOnDual (G i) (X i) (c i) (sq i) :=
  have rank := hG.enum_of_matrix.un
  brisk_onDual (a := 0) hG hX hc form short (fun _ => le_rfl) (fun i => by simpa using nonneg i)
    fun o _ _ gram shift pos _ => swift_drawAll (rank.le o) gram shift (hs.le o) pos (have := rank.le o; by poly)

/-- Remark 1.6 (b), second sentence. Let `w(m) = ω(√log m)`. Klein's sampler, applied to the basis of `Λ♯` that the
algorithm of Lemma A.1 computes from a full-rank set as in Theorem 1.4 (a), yields samples of width `s ≥ m w(m)` up to a
negligible statistical distance, in polynomial time. -/
theorem klein_dual {w : ℕ → ℝ} (hw : Tendsto (fun m : ℕ => w m / √(log m)) atTop atTop) :
    (∃ ε, Negligible ε ∧ ∀ᶠ m : ℕ in atTop, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → ℚ) (sq : ℚ),
      Matrix.PosDef G →
      IsShortDual G X ((12 * m) ^ 2) → m * w m ≤ √sq →
        ∃ μ, (kleinOnDual G X c sq).Dist .fair μ ∧ μ.totalVariation (Ball.gaussInts G (sq • 1) c) ≤ ε m) ∧
    ∀ {Γ : Ctx} {m : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {c : ∀ i, Fin (m i) → ℚ} {sq : Γ.ι → ℚ},
      Poly Γ G → Poly Γ X → Poly Γ c → Poly Γ sq → (∀ i, Matrix.PosDef (G i)) →
      (∀ i, IsShortDual (G i) (X i) ((12 * m i) ^ 2)) → (∀ i, 0 ≤ sq i) →
      Brisk Γ (fun _ => ⊤) fun i => kleinOnDual (G i) (X i) (c i) (sq i) := by
  have grows : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 1 ≤ w m / 12 ∧ log (2 * m + 4) / π ≤ (w m / 12) ^ 2 := by asymp
  refine ⟨⟨fun m => m * (10 * 2⁻¹ ^ m + 4.02 * exp (-(π * (w m / 12) ^ 2))), by asymp, ?_⟩, brisk_kleinOnDual⟩
  filter_upwards [grows] with m ⟨pos, one_le, large⟩ G X c sq hG hX wide
  exact dist_kleinOnDual hG hX pos one_le large (le_of_eq_of_le (by ring) wide)

/-! ## Sublattices of `ℤ^m'` (Remark 1.6 (c)) -/

section
variable {m m' : ℕ} {B : Matrix (Fin m) (Fin m') ℤ}

/-- PAPER. Remark 1.6 (c): `m` of the projections are linearly independent. -/
theorem finrank_columns (h : Matrix.PosDef (B * Bᵀ)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (ratM Bᵀ).row)) = m := by
  have unit : IsUnit (ratM B * (ratM B)ᵀ) := by simpa only [Matrix.map_mul] using! h.map_intCast.isUnit
  calc _ = (ratM B)ᵀ.rank := (rank_eq_finrank_span_row _).symm
    _ = (ratM B * (ratM B)ᵀ).rank := by rw [rank_self_mul_transpose, rank_transpose]
    _ = m := (rank_of_isUnit _ unit).trans (Fintype.card_fin m)

/-- The numbers of `m` linearly independent ones among the columns. -/
@[expose] noncomputable def freeColumns (h : Matrix.PosDef (B * Bᵀ)) (i : Fin m) : Fin m' :=
  indepIdx ℚ (ratM Bᵀ).row (i.cast (finrank_columns h).symm)

theorem det_projectionSet_ne (h : Matrix.PosDef (B * Bᵀ)) : (projectionSet B (freeColumns h)).det ≠ 0 := by
  have columns : LinearIndependent ℚ fun i => ratV (projectionSet B (freeColumns h) i) :=
    (linearIndependent_indepIdx (K := ℚ) (ratM Bᵀ).row).comp _ (Fin.cast_injective _)
  rw [← det_map_ne_zero (f := Int.castRingHom ℚ) Int.cast_injective, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  exact linearIndependent_rows_iff_isUnit.1 columns

/-- PAPER. Remark 1.6 (c) and Section 26.3: the vector `y` with the integers `b(y, e_i) = B i j` lies in `Λ♯`, is the
orthogonal projection to `Λ_ℚ` of the standard basis vector `e_j`, and has norm at most `1`. These vectors span `Λ_ℚ`
(`finrank_columns`). -/
theorem projections (h : Matrix.PosDef (B * Bᵀ)) (j : Fin m') : let y := Pair.ofDual (B * Bᵀ) (Bᵀ j)
    y ∈ Pair.dualLat (B * Bᵀ) ∧ (∀ i, ratM B i ⬝ᵥ (Pi.single j 1 - y ᵥ* ratM B) = 0) ∧ dualSq (B * Bᵀ) (Bᵀ j) ≤ 1 := by
  set P := (ratM B)ᵀ * (ratM (B * Bᵀ))⁻¹ * ratM B with hP
  have fixes : ratM B * P = ratM B := by
    rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_map, ← Matrix.map_mul,
      mul_nonsing_inv _ h.map_intCast.isUnit_det, Matrix.one_mul]
  have square : Pᵀ * P = P := by
    rw [hP, transpose_mul, transpose_mul, transpose_nonsing_inv, h.map_intCast.isSymm.eq, transpose_transpose,
      Matrix.mul_assoc, Matrix.mul_assoc, ← hP, fixes, ← Matrix.mul_assoc]
  have column : Pair.ofDual (B * Bᵀ) (Bᵀ j) ᵥ* ratM B = P.col j := by
    rw [hP, Matrix.mul_assoc, ← mulVec_transpose]
    rfl
  refine ⟨(Pair.mem_dualLat h).2 ⟨_, rfl⟩, fun i => ?_, ?_⟩
  · rw [column, dotProduct_sub, dotProduct_single_one]
    exact sub_eq_zero.2 (congrFun₂ fixes i j).symm
  have sq_le : P j j * P j j ≤ P j j :=
    (Finset.single_le_sum (fun l _ => mul_self_nonneg (P l j)) (Finset.mem_univ _)).trans_eq (congrFun₂ square ..)
  rw [show dualSq (B * Bᵀ) (Bᵀ j) = P j j by rw [hP, Matrix.mul_assoc]; rfl]
  nlinarith

/-- PAPER. Remark 1.6 (c): `m` linearly independent projections form a full-rank set in `Λ♯` of norm at most `1`. -/
theorem isShortDual_projectionSet (h : Matrix.PosDef (B * Bᵀ)) {σ : Fin m → Fin m'}
    (det_ne : (projectionSet B σ).det ≠ 0) :
    IsShortDual (B * Bᵀ) (projectionSet B σ) 1 :=
  ⟨det_ne, fun i => (projections h (σ i)).2.2⟩

end

private theorem log_div_pi_pos (m : ℕ) : 0 < log (2 * m + 4) / π :=
  div_pos (log_pos (by linarith [m.cast_nonneg (α := ℝ)])) pi_pos

private theorem log_div_pi_le {m : ℕ} {sq : ℚ} (wide : √(log (2 * m + 4) / π) ≤ √sq) :
    0 < sq ∧ log (2 * m + 4) / π * (1 : ℚ) ≤ sq := by
  have pos : (0 : ℝ) < sq := sqrt_pos.1 ((sqrt_pos.2 (log_div_pi_pos m)).trans_le wide)
  exact ⟨mod_cast pos, by simpa using (sqrt_le_sqrt_iff pos.le).1 wide⟩

/-- Remark 1.6 (c), fourth sentence, and Section 26.3. For a sublattice of `ℤ^m'` the classical sampler samples from
`D_{Λ♯,s,c}` for all `s ≥ (log(2m + 4)/π)^(1/2)` (on bits: within `2 · 2^(-n)`, for every accuracy `n ≥ max(m, 2)`), in
time polynomial in the input length and `n`. -/
theorem sublattice_sampler :
    (∀ {m m' n} {B : Matrix (Fin m) (Fin m') ℤ} {σ}, Matrix.PosDef (B * Bᵀ) → (projectionSet B σ).det ≠ 0 →
      ∀ (c : Fin m → ℚ) {sq : ℚ}, m ≤ n → 2 ≤ n → √(log (2 * m + 4) / π) ≤ √sq →
      ∃ μ, (sublatticeSampler c sq B σ n).Dist .fair μ ∧ μ.totalVariation (Ball.gaussInts (B * Bᵀ) (sq • 1) c) ≤
        2 * 2⁻¹ ^ n) ∧
    ∀ {Γ : Ctx} {m m' n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (m i)) (Fin (m' i)) ℤ} {c : ∀ i, Fin (m i) → ℚ} {sq : Γ.ι → ℚ}
      (h : ∀ i, Matrix.PosDef (B i * (B i)ᵀ)), PolyU Γ m' → Poly Γ B → Poly Γ c → Poly Γ sq → PolyU Γ n →
      (∀ i, √(log (2 * m i + 4) / π) ≤ √(sq i)) →
      Brisk Γ (fun _ => ⊤) fun i => sublatticeSampler (c i) (sq i) (B i) (freeColumns (h i)) (n i) := by
  refine ⟨fun h det_ne c sq rank_le two_le wide => ?_, fun {Γ m m' n B c sq} h columns hB hc hs hn wide => ?_⟩
  · obtain ⟨pos, le⟩ := log_div_pi_le wide
    exact Alg.Close.step (.step (close_onDual h (isShortDual_projectionSet h det_ne) pos (log_div_pi_pos _).le le
      fun H t form widths => BLPRS.close_sampleZ_le form pos widths rank_le two_le))
  · have rows := hc.enum_of_fun
    have chosen : Poly Γ fun i => indepIdx ℚ (ratM (B i)ᵀ).row := .indepIdx (.const 1) (by poly)
    have projections : Poly Γ fun i => (B i)ᵀ := .transpose (.fin columns) hB
    have set : Poly Γ fun i => projectionSet (B i) (freeColumns (h i)) := chosen.share fun chosen =>
      .submatrix_rows rows.weaken projections.weaken (chosen.weaken.app (.fin_cast .var))
    have short i := isShortDual_projectionSet (h i) (det_projectionSet_ne (h i))
    refine Feas.step_share (a := fun i => B i * (B i)ᵀ) (by poly) fun form => ?_
    refine .bind (.step _ set.weaken) (brisk_onDual form.weaken .var hc.weaken⁺ (fun p => h p.1.1)
      (fun p => (Alg.out_step.1 p.2.2).symm ▸ short p.1.1) (fun _ => (log_div_pi_pos _).le)
      (fun p => (log_div_pi_le (wide p.1.1)).2) fun o _ _ gram shift pos widths => ?_)
    have accuracy := hn.weaken.weaken.le o
    exact BLPRS.swift_sampleZ (rows.un.weaken.weaken.le o) gram shift (hs.weaken.weaken.le o) (by poly) (by poly) pos
      (fun _ => (log_div_pi_le (wide _)).1) widths

open Common P02 in
open Euclid (dual) in
/-- PAPER. Remark 1.6 (c), fourth sentence, for the sampler that computes with real numbers ([BLPRS13, Lemma 2.3]). The
columns of `C` are the basis that the algorithm of Lemma A.1 computes, as vectors of `ℚ^m'`. The output has exactly the
law `D_{Λ♯,s,c}`, moved by `-c`. -/
theorem sublattice_sampler_exact {m m' : ℕ} {B : Matrix (Fin m) (Fin m') ℤ} {σ} (h : Matrix.PosDef (B * Bᵀ))
    (det_ne : (projectionSet B σ).det ≠ 0) {s : ℝ} (wide : √(log (2 * m + 4) / π) ≤ s) :
    let W := basisOfFullRank (ratM (B * Bᵀ))⁻¹ (projectionSet B σ)
    let C := dualOf (ratM B)ᵀ * Wᵀ.map (↑)
    ∀ c ∈ linearSpan (latticeOf (ratM B)ᵀ),
      let t := BLPRS.Exact.sample (fun j => toSpace (C.col j)) s (-c)
      t.Distributed (.fresh BLPRS.Exact.answer) (QL.cosetLaw (dual (latticeOf (ratM B)ᵀ)) s (-c)) ∧
        BLPRS.Exact.Takes m' t (20000 * (m + 1) ^ 2 * (m' + 1)) := by
  intro W C c hc
  have unit : IsUnit Wᵀ.det := by rw [det_transpose]; exact isUnit_det_basisOfFullRank _ det_ne
  have short i : gsSq (rowsGram (ratM (B * Bᵀ))⁻¹ W) i ≤ 1 := gsSq_basis_le h (isShortDual_projectionSet h det_ne) i
  clear_value W
  have gram : colGram (ratM B)ᵀ = ratM (B * Bᵀ) := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  have primal : HasIndependentColumns (ratM B)ᵀ := isBasis_iff_det_colGram.2 (gram ▸ h.map_intCast.isUnit_det.ne_zero)
  have basis : HasIndependentColumns C := primal.isBasis_dualOf.mul_int unit.ne_zero
  have lattice : latticeOf C = dual (latticeOf (ratM B)ᵀ) := (latP_mul _ unit).trans primal.lat_dualOf
  have dualGram : colGram C = rowsGram (ratM (B * Bᵀ))⁻¹ W := by
    rw [← gram, ← primal.colGram_dualOf]
    simp only [C, colGram, rowsGram_eq, transpose_mul, Matrix.mul_assoc, transpose_map, transpose_transpose]
    rfl
  have norms : maxGramSchmidtNorm (fun j => toSpace (C.col j)) ≤ 1 :=
    (basis.isGram.maxGramSchmidtNorm_le_iff zero_le_one).2 fun i => by rw [dualGram, one_pow]; exact_mod_cast short i
  have pos : 0 < s := (sqrt_pos.2 (log_div_pi_pos m)).trans_le wide
  have isBasis : IsBasis (fun j => toSpace (C.col j)) (dual (latticeOf (ratM B)ᵀ)) :=
    ⟨basis.linearIndependent, lattice⟩
  have widths i :
      ‖InnerProductSpace.gramSchmidt ℝ (fun j => toSpace (C.col j)) i‖ * √(log (2 * m + 4) / π) ≤ s :=
    (mul_le_of_le_one_left (sqrt_nonneg _)
    ((Euclid.norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i).trans norms)).trans wide
  have center : -c ∈ linearSpan (dual (latticeOf (ratM B)ᵀ)) :=
    by rw [(isLat_latP _).linearSpan_dual]; exact neg_mem hc
  exact isBasis.2 ▸ BLPRS.Exact.distributed_sample m m' _ s (-c) isBasis.1 (isBasis.linearSpan_eq ▸ center) pos widths

/-- PAPER. Remark 1.6 (c), Section 26.3 and the second item of the Limitations in the Overview: hence the program
samples for all `s` for which `Σ = s²` satisfies (Width) or (Width for radius `1`), and for all `s ≥ C √m`, with
`C = 1`. -/
theorem SublatticeProgram.of_width {P} (h : SublatticeProgram P) : ∃ _ : BLPRS.Reals,
    ∀ (m m' : ℕ) (B : Matrix (Fin m) (Fin m') ℤ), Matrix.PosDef (B * Bᵀ) → 1 ≤ m → ∃ σ,
      ∀ (n : ℕ) (c : Fin m → ℚ) (sq : ℚ),
      m ≤ n → 2 ≤ n → 0 < sq → let Sg : Matrix (Fin m) (Fin m) ℝ := (sq : ℝ) • 1
      (√m ≤ √sq ∨ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ (WidthCond Sg ε ∨ Ball.TraceCond Sg ε √(8 * π))) →
      SamplesBy P n (n, UnaryNumber.mk m', B, c, sq) (sublatticeSampler c sq B σ n) (B * Bᵀ) c sq (2 * 2⁻¹ ^ n) := by
  refine h.2.imp fun _ h m m' B form hm => (h m m' B form).imp fun σ h n c sq rank_le two_le pos => ?_
  intro Sg wide
  refine h.2 n c sq rank_le two_le ?_
  have : NeZero m := ⟨by omega⟩
  have root : 0 < √sq := sqrt_pos.2 (mod_cast pos)
  have square : Sg = √sq ^ 2 • 1 := by rw [sq_sqrt (mod_cast pos.le)]
  rw [square] at wide
  simp only [width_scalar_iff root, Ball.traceCond_scalar_iff root, Fintype.card_fin] at wide
  obtain wide | ⟨ε, h0, h1, wide | wide⟩ := wide
  · exact le_trans (by logs [log (2 * m + 4) / π ≤ m]) wide
  · exact (sqrt_log_le_leastWidth _ h0 h1).trans wide
  · exact (Ball.le_leastWidthOne _ h0 h1).2.trans wide

/-! ## On the machine -/

open Common in
private theorem exists_samplesBy {ι : Type} {u m : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}
    {t : ∀ i, Alg coinSig (Fin (m i) → ℤ)} (h : Brisk (told u x) (fun _ => ⊤) t) :
    ∃ᵈ s : Made,
      ∀ i G c sq e, Matrix.PosDef G → 0 < sq →
        (∃ ν, (t i).Dist .fair ν ∧ ν.totalVariation (Ball.gaussInts G (sq • 1) c) ≤ e) →
      SamplesBy s.oalg (u i) (x i) (t i) G c sq e := by
  obtain ⟨s, draws⟩ := exists_draws (h.bind (k := fun _ y => .pure (some y)) (.pure Poly.var.some))
  refine ⟨s, fun i G c sq e hG pos ⟨ν, law, near⟩ =>
    ⟨(draws i).1, (draws i).2.2 _ fun _ below => ⟨ν, below.eq_of_dist (law.map _), fun S => ?_⟩⟩⟩
  rw [IntLat.gaussProb_eq hG (by simpa using! hG.map_intCast.smul pos)]
  exact (PMF.abs_pr_sub_le_tv ..).trans near

open Common in
/-- The program computes `u` from its input. -/
private theorem SamplesBy.after {α : Type} [Enc α] {P : PolyOracleProgram} {g : Ticker} {u m : ℕ} {x : α} {t G c sq e}
    (h : SamplesBy P u x (m := m) t G c sq e) (finds : g.Finds u x) : SamplesBy (P.after g) u x t G c sq e :=
  ⟨PolyOracleProgram.Behaves.after finds h.2.halts h.1, PolyOracleProgram.Runs.after finds h.2⟩

/-- Remark 1.6 (b), second sentence, on the machine. -/
theorem exists_kleinProgram : ∃ᵈ s : Common.Made, KleinProgram s.oalg := by
  let ι := Σ m, {x : Matrix (Fin m) (Fin m) ℤ × Matrix (Fin m) (Fin m) ℤ × (Fin m → ℚ) × ℚ //
    Matrix.PosDef x.1 ∧ IsShortDual x.1 x.2.1 ((12 * m) ^ 2) ∧ 0 ≤ x.2.2.2}
  obtain ⟨-, hx⟩ := Common.poly_told (ι := ι) (u := 0) (x := (·.2.1))
  obtain ⟨s, samples⟩ := exists_samplesBy (brisk_kleinOnDual hx.fst hx.snd.fst hx.snd.snd.fst hx.snd.snd.snd
    (·.2.2.1) (·.2.2.2.1) (·.2.2.2.2))
  refine ⟨s, inferInstance, fun w hw => (klein_dual hw).1.imp fun ε h =>
    ⟨h.1, h.2.mono fun m near G X c sq form short pos wide => ?_⟩⟩
  exact samples ⟨m, (G, X, c, sq), form, short, pos.le⟩ _ _ _ _ form pos (near G X c sq form short wide)

/-- Remark 1.6 (c), Section 26.3 and the Limitations in the Overview, on the machine. -/
theorem exists_sublatticeProgram : ∃ᵈ s : Common.MadeAfter, SublatticeProgram s.oalg := by
  let ι := ℕ × Σ m m', {x : Matrix (Fin m) (Fin m') ℤ × (Fin m → ℚ) × ℚ //
    Matrix.PosDef (x.1 * x.1ᵀ) ∧ √(log (2 * m + 4) / π) ≤ √x.2.2}
  obtain ⟨hn, hx⟩ := Common.poly_told (ι := ι) (u := (·.1)) (x := fun i => (i.1, UnaryNumber.mk i.2.2.1, i.2.2.2.1))
  obtain ⟨s, samples⟩ := exists_samplesBy
    (sublattice_sampler.2 (fun i : ι => i.2.2.2.2.1) hx.snd.fst hx.snd.snd.fst hx.snd.snd.snd.fst hx.snd.snd.snd.snd hn
      (·.2.2.2.2.2))
  obtain ⟨g, finds⟩ :=
    Common.exists_ticker_given (Poly.given (x := fun i : ι => (i.1, UnaryNumber.mk i.2.2.1, i.2.2.2.1))).fst
  refine ⟨(g, s), rfl, inferInstance, fun m m' B form => ?_⟩
  exact ⟨freeColumns form, det_projectionSet_ne form, fun n c sq rank_le two_le wide =>
    (samples (n, ⟨m, m', (B, c, sq), form, wide⟩) _ _ _ _ form (log_div_pi_le wide).1
      (sublattice_sampler.1 form (det_projectionSet_ne form) c rank_le two_le wide)).after (finds _)⟩

/-- Section 26.3 and the Limitations in the Overview: list decoding up to distance `1`, on the machine. -/
theorem exists_sublatticeLists : ∃ᵈ (s : Machine.Source) (C : ℕ), Ball.SublatticeLists s.plain C := by
  let data (x : Ball.Embedded) := (UnaryNumber.mk x.m', x.B, x.t)
  have input : Poly (.given data) data := .given
  have fast : Brisk (.given data) (fun _ => ⊤) fun x => Ball.roundPoints (S := noInterface) x.B x.t :=
    Ball.feas_roundPoints input.fst input.snd.fst input.snd.snd
  obtain ⟨s, C, runs⟩ := fast.exists_fp fun _ => Alg.sure_val _
  obtain ⟨E, -, events⟩ := fast.events
  refine ⟨s, C, _, runs C le_rfl, fun x v => ?_⟩
  have := Alg.Halts.of_events (events x)
  exact (Ball.sure_roundPoints x.basis x.t).val v

end QL.Part1

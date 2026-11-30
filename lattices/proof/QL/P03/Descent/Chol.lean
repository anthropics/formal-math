/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Real.Radical
public import QL.Text.Alg.Value.Always
public import QL.Algo.Lattice.Rat.Chol
public import QLStatement.P03.Text.Two.Ideal
public import QL.Run.Texts.Ask
public import QL.Text.Alg.Value.NoCalls
import QL.Algo.Lattice.Rat.Elimination
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Algo.Lattice.Basis.Poly
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
import QL.Poly.Given.Held
import QL.LinAlg.Positive.Factor
import QL.Lattice.Geometry.Transference
import QL.Algo.Lattice.Basis.FullRank
import QL.Num.Logs.Basic
import QL.LinAlg.Form.Rational
import QL.LinAlg.Matrix.Inverse

/-! # Paper 3: approximate square roots (B.1), lattices that are not of full rank (Remark 15.3) -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid Matrix Real
open QL.Common (query askAns)

variable {n r : ℕ} {S : Interface}

/-! ## Profiles -/

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : Fin r → F} {T x : ℝ}

theorem norm_gs_pos (hb : LinearIndependent ℝ b) (i) : 0 < ‖gramSchmidt ℝ b i‖ :=
  norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i hb)

/-- PAPER. P03 Section 15: `2^(A_B(t))` is the cubicity-defect of `B` relative to `2^t`. -/
theorem two_rpow_area (hb : LinearIndependent ℝ b) (t : ℝ) :
    2 ^ area b t = ∏ i, max 1 (‖gramSchmidt ℝ b i‖ / 2 ^ t) := by
  have mono : Monotone fun x : ℝ => (2 : ℝ) ^ x := fun _ _ => rpow_le_rpow_of_exponent_le one_le_two
  rw [area, rpow_sum_of_pos two_pos]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mono.map_max, max_comm, rpow_zero, rpow_sub two_pos, profile, rpow_logb two_pos (by norm_num) (norm_gs_pos hb i)]

theorem area_le_logb (hb : LinearIndependent ℝ b) (hT : 0 < T) (hx : 0 < x) :
    area b (logb 2 T) ≤ logb 2 x ↔ ∏ i, max 1 (‖gramSchmidt ℝ b i‖ / T) ≤ x := by
  rw [le_logb_iff_rpow_le one_lt_two hx, two_rpow_area hb, rpow_logb two_pos (by norm_num) hT]

theorem height_le_logb (hb : 0 < maxGramSchmidtNorm b) (hT : 0 < T) (hx : 0 < x) :
    height b (logb 2 T) ≤ logb 2 x ↔ maxGramSchmidtNorm b / T ≤ x := by
  rw [← logb_le_logb one_lt_two (div_pos hb hT) hx, logb_div hb.ne' hT.ne', height]

end

theorem area_height_cols (B : QMat n) (t : ℝ) : area (fam (cols B)) t = area (toSpace ∘ B.col) t ∧
    height (fam (cols B)) t = height (toSpace ∘ B.col) t := by
  have cast {k : ℕ} (e : k = n) (b : Fin n → Vec (Fin n)) :
      area (b ∘ Fin.cast e) t = area b t ∧ height (b ∘ Fin.cast e) t = height b t := by
    subst e
    exact ⟨rfl, rfl⟩
  rw [cols, fam_ofFn]
  exact cast ..

/-! ## Approximate square roots -/

/-- The matrix `M = Δ' M₀` of the proof of Lemma B.1. -/
abbrev chol (G : QMat r) (j : ℕ) : QMat r := cholBelow j G

theorem sure_cholText {G : QMat r} {j : ℕ} {ans : AllowedAnswers S} (hG : G.PosDef) :
    (cholText G j).Sure ans (· = chol G j) :=
  (Alg.sure_ldl hG).bind fun _ eliminated => eliminated ▸ .step rfl

instance {G : QMat r} {j : ℕ} : Alg.NoCalls (cholText G j : Alg S _) := by walk !

theorem always_cholText {G : QMat r} {j : ℕ} (hG : G.PosDef) : (cholText G j : Alg S _).Always (chol G j) := by
  obtain ⟨M, run⟩ : ∃ M, (cholText G j : Alg S _).Always M :=
    ⟨_, .bind (.bind (.forEach fun _ _ => .step) (by exact .step)) (by exact .step)⟩
  exact run.congr (sure_cholText hG _ ((run.dist (.on ⊤)).out (by simp)))

/-- What follows `cholText` runs on the matrix `chol G j`. -/
theorem wp_cholText_bind {α : Type} {G : QMat r} {j : ℕ} (hG : G.PosDef) {k : QMat r → Alg S α} {L : Laws S} (f) :
    ((cholText G j).bind k).wp (L.fn 0) 0 f = (k (chol G j)).wp (L.fn 0) 0 f :=
  ((always_cholText hG).dist L _).trans (PMF.tsum_pure_mul ..)

/-- The elimination has `r` rounds and makes no call. -/
theorem wp_cholText_le {G : QMat r} {j : ℕ} {L : Laws S} {p τ} : (cholText G j).wp (L.fn p) τ 0 ≤ r * τ + τ := by
  have rounds : Alg.Spends ⊤ ⊤ L p τ (cholText G j) (r * (0 + τ) + τ) ⊤ :=
    .finish (P := ⊤) (.finish (.forEach ⊤ trivial fun _ _ _ _ _ _ => .step trivial) fun _ _ => .step trivial)
      fun _ _ => .step trivial
  simpa using rounds.cost

/-- The procedure of Remark 15.3 makes one call. -/
theorem wp_transVia_le {j : ℕ} {B : List (QVec n)} {T : ℚ} {L : Laws (Common.Ask TransQ TransA)} {p τ y}
    (hp : ∀ x, p (.inr x) ≤ y) : (transVia j B T).wp (L.fn p) τ 0 ≤ B.length * τ + τ + y :=
  Alg.wp_bind_le (L.good p) wp_cholText_le fun M _ => (Alg.wp_ask_le L p τ (.inr ⟨_, M, T⟩)).trans (hp _)

/-- P03 Lemma B.1, for the output of `cholText`; the running time is `brisk_cholText`. -/
theorem chol_spec {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) {j : ℕ} (_hj : 1 ≤ j) :
    ((chol G j)ᵀ * chol G j - (1 - 2⁻¹ ^ j : ℚ) • G).PosSemidef ∧ (G - (chol G j)ᵀ * chol G j).PosSemidef := by
  have hM : ((chol G j)ᵀ * chol G j).IsSymm := isSymm_transpose_mul_self _
  refine ⟨posSemidef_iff_quad.2 ⟨hM.sub (hG.isSymm.smul _), fun x => ?_⟩,
    posSemidef_iff_quad.2 ⟨hG.isSymm.sub hM, fun x => ?_⟩⟩
  · simpa using (quad_cholBelow hG j x).1
  · simpa using (quad_cholBelow hG j x).2

/-- The columns of a matrix, as points. -/
noncomputable abbrev colsR (M : Matrix (Fin n) (Fin r) ℚ) : Fin r → Vec (Fin n) := fun j => toSpace (M.col j)

section
variable {j : ℕ} {B : List (QVec n)}

variable (hB : Indep B) (hj : 1 ≤ j)
include hj

private theorem slack_pos : (0 : ℝ) < 1 - 2⁻¹ ^ j := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

include hB

/-- The vector with given coefficients is not longer in the basis `M` than in the basis `B`, and shorter by at most the
factor `√(1 - 2^(-j))`. -/
private theorem familyDistorts_chol : FamilyDistorts √(1 - 2⁻¹ ^ j) 1 (fam B) (colsR (chol (gramL B) j)) := by
  obtain ⟨lower, upper⟩ := chol_spec hB.posDef hj
  refine (familyDistorts_iff_quad (sqrt_pos.2 (slack_pos hj)) one_pos).2 fun x => ?_
  replace lower := Matrix.PosSemidef.quad_nonneg (Matrix.posSemidef_map_ratCast_iff.2 lower) x
  replace upper := Matrix.PosSemidef.quad_nonneg (Matrix.posSemidef_map_ratCast_iff.2 upper) x
  rw [gram_fam, show gram ℝ (colsR _) = _ from Common.gram_pt_col _, sq_sqrt (slack_pos hj).le, one_pow, one_mul]
  simpa [Matrix.map_sub, Matrix.map_smul', ] using! And.intro lower upper

theorem isBasis_chol : Common.HasIndependentColumns (chol (gramL B) j) :=
  Common.isBasis_iff_real.2 ((familyDistorts_chol hB hj).indep hB)

private theorem norm_gs_chol_pos (i) : 0 < ‖gramSchmidt ℝ (colsR (chol (gramL B) j)) i‖ :=
  norm_gs_pos ((Common.linearIndependent_pt).2 (isBasis_chol hB hj)) i

/-- P03, Appendix B.3, last rule: the approximate square root does not increase `A_B(t)`. -/
theorem area_chol (t : ℝ) : area (colsR (chol (gramL B) j)) t ≤ area (fam B) t := by
  refine Finset.sum_le_sum fun i _ => max_le_max_right _ (sub_le_sub_right ?_ _)
  exact logb_le_logb_of_le one_lt_two (norm_gs_chol_pos hB hj i)
    (((familyDistorts_chol hB hj).norm_gramSchmidtVector_le hB i).trans_eq (one_mul _))

/-- P03, Appendix B.3, last rule: the approximate square root does not increase `H_B(t)`. -/
theorem height_chol (t : ℝ) : height (colsR (chol (gramL B) j)) t ≤ height (fam B) t := by
  obtain rfl | ne := eq_or_ne B []
  · simp [height, Euclid.maxGramSchmidtNorm]
  refine sub_le_sub_right (logb_le_logb_of_le one_lt_two ?_ ?_) _
  · exact (norm_gs_chol_pos hB hj ⟨0, List.length_pos_iff.2 ne⟩).trans_le
      (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ _)
  · exact ((familyDistorts_chol hB hj).maxGramSchmidtNorm_le hB).trans_eq (one_mul _)

end

/-! ## Algorithms as in Definition 15.2 for lattices given by lists -/

/-- `R` is an algorithm as in Definition 15.2 for the lattices in `ℚ^n` whose rank satisfies `K`. -/
@[expose] def Transfers (L : Laws S) (R : List (QVec n) → ℚ → Alg S (Option (TransOut n))) (g g' : ℝ) (A H : EReal)
    (K : ℕ → Prop) :
    Prop :=
  ∀ B (T : ℚ), Indep B → K B.length → 0 < T → area (fam B) (logb 2 T) ≤ A → height (fam B) (logb 2 T) ≤ H →
    (R B T).prob L (fun o => ¬∃ a ∈ o, IsOut B (g * T) (g' / T) a) ≤ 1 / 2

variable {g g' : ℝ} {A H : EReal} {j : ℕ} {B : List (QVec n)} {𝒪 : Common.RandomFunction TransQ TransA}
  {bd : TransQ → ℕ}

theorem IsOut.mono {b₁ b₂ b₁' b₂' : ℝ} {o} (h : IsOut B b₁ b₁' o) (le : b₁ ≤ b₂) (le' : b₁' ≤ b₂') :
    IsOut B b₂ b₂' o := by
  obtain v | y := o
  · exact ⟨h.1, fun x hx => (h.2 x hx).trans le⟩
  · obtain ⟨mem, ne, short⟩ := h
    exact ⟨mem, ne, short.trans le'⟩

theorem Transfers.mono {L : Laws S} {R : List (QVec n) → ℚ → Alg S (Option (TransOut n))} {K K' : ℕ → Prop}
    {g₁ g₁' : ℝ} {A₁ H₁ : EReal} (h : Transfers L R g g' A H K) (hg : g ≤ g₁) (hg' : g' ≤ g₁') (hA : A₁ ≤ A)
    (hH : H₁ ≤ H) (hK : ∀ r, K' r → K r) : Transfers L R g₁ g₁' A₁ H₁ K' := by
  intro B T hB len hT hA' hH'
  refine (Alg.prob_mono ?_).trans (h B T hB (hK _ len) hT (hA'.trans hA) (hH'.trans hH))
  exact fun _ _ no ⟨a, ha, out⟩ => no ⟨a, ha, out.mono (by gcongr) (by gcongr)⟩

/-- The laws `L` answer the queries by `𝒪`. -/
abbrev AnswersBy (L : Laws TransAsk) (𝒪 : Common.RandomFunction TransQ TransA) : Prop := ∀ x, L (.inr x) = {𝒪 x}

theorem answersBy_askLaws : AnswersBy (Common.askLaws bd 𝒪.spec) (𝒪.clip bd) := fun _ => Set.image_singleton

variable {L : Laws TransAsk}

/-- One query, whose solutions are mapped to values with the property `P`. -/
private theorem prob_query {α : Type} {x : TransQ} {Q : Common.Search TransQ TransA} (hL : AnswersBy L 𝒪)
    (h : 𝒪.Solves Q (1 / 2)) (hx : Q.IsInstance x) {f : TransA x → α} {P : α → Prop}
    (hf : ∀ y, Q.IsSolution x y → P (f y)) :
    ((query (O := TransA) x).bind fun o => .pure (o.map f)).prob L (fun o => ¬∃ a ∈ o, P a) ≤ 1 / 2 := by
  rw [Alg.prob_bind_pure]
  refine (Alg.prob_ask_le (r := 1 / 2) ?_).trans_eq (by rw [ENNReal.ofReal_div_of_pos two_pos]; simp)
  rw [hL]
  rintro _ rfl
  have wins : 1 / 2 ≤ (𝒪 x).prob {o | ∃ y ∈ o, Q.IsSolution x y} := h x hx
  calc _ ≤ (𝒪 x).prob {o | ∃ y ∈ o, Q.IsSolution x y}ᶜ := by
        refine PMF.pr_mono _ ?_
        rintro _ no ⟨y, rfl, hy⟩
        exact no ⟨_, rfl, hf y hy⟩
    _ ≤ 1 / 2 := by linarith [(𝒪 x).pr_compl {o | ∃ y ∈ o, Q.IsSolution x y}]

private theorem isFull_ofFn (len : r = latticeRank (latL B)) {v : Fin r → QVec n} (hv : LinearIndependent ℚ v)
    (mem : ∀ i, toSpace (v i) ∈ latL B) : IsFull (latL B) (fam (List.ofFn v)) :=
  ⟨indep_ofFn.2 hv, fam_ofFn v ▸ fun _ => mem _, List.length_ofFn.trans len⟩

theorem transfers_direct {K : ℕ → Prop} (hL : AnswersBy L 𝒪) (h : 𝒪.Solves (.all K (Transfer g g' A H)) (1 / 2))
    (hn : K n) : Transfers L (transDirect (n := n)) g g' A H (· = n) := by
  intro B T hB len hT hA hH
  set M : QMat n := of fun i j => B.getD j 0 i
  have columns : B = cols M := List.ext_getElem (by simp [cols, len]) fun i _ _ =>
    (List.getElem_eq_getD 0).trans (List.getElem_ofFn (f := M.col) _).symm
  have lat : Common.latticeOf M = latL B := by rw [columns, lat_eq_latL]
  rw [columns, (area_height_cols ..).1] at hA
  rw [columns, (area_height_cols ..).2] at hH
  refine prob_query hL h (x := ⟨n, M, T⟩) ⟨hn, indep_cols.1 (columns ▸ hB), hT, hA, hH⟩ ?_
  rintro (v | y) ⟨mem, short⟩
  · exact ⟨isFull_ofFn (len.symm.trans hB.rk_latL.symm) mem.2 fun i => lat ▸ mem.1 i, List.forall_mem_ofFn_iff.2 short⟩
  · exact ⟨lat ▸ mem, short⟩

/-- The passage from `M` to `B` multiplies the norms of lattice vectors by at most `1/√(1 - 2^(-j))`. -/
private theorem isOut_back (hB : Indep B) (hj : 1 ≤ j) {v : Fin B.length → QVec B.length} {c : ℝ}
    (hv : Common.AreIndependentLatticeVectors (chol (gramL B) j) v) (hc : ∀ i, ‖toSpace (v i)‖ ≤ c) (b') :
    IsOut B (c / √(1 - 2⁻¹ ^ j)) b' (.inl (List.ofFn fun i => back B (chol (gramL B) j) (v i))) := by
  have basis := isBasis_chol hB hj
  obtain ⟨mem, indep⟩ := basis.isFull_back (B := (rowsOf B)ᵀ) (Common.isBasis_iff_real.2 hB) hv
  simp only [back, ← mulVec_transpose]
  refine ⟨isFull_ofFn hB.rk_latL.symm indep mem, List.forall_mem_ofFn_iff.2 fun i => ?_⟩
  exact (basis.norm_back_le (B := (rowsOf B)ᵀ) (familyDistorts_chol hB hj) _).trans
    (by grw [div_eq_inv_mul, ← hc i])

/-- The last rule of Appendix B.3, for solutions of SIVP. -/
theorem sivp_back (hB : Indep B) (hj : 1 ≤ j) {γ : ℝ} (hγ : 0 ≤ γ) {v : Fin B.length → QVec B.length}
    (hv : (Common.SIVP B.length γ).IsSolution (chol (gramL B) j) v) :
    IsOut B (γ / √(1 - 2⁻¹ ^ j) * successiveMinimum (latL B) B.length) 0
      (.inl (List.ofFn fun i => back B (chol (gramL B) j) (v i))) := by
  rw [div_mul_eq_mul_div]
  have minimum := (((familyDistorts_chol hB hj).biLipschitz hB).lam_le B.length).trans_eq (one_mul _)
  exact isOut_back hB hj hv.1 (fun i => (hv.2 i).trans (mul_le_mul_of_nonneg_left minimum hγ)) 0

/-- The passage from `M` to `B` does not increase the norm of a dual vector. -/
private theorem isOut_backDual (hB : Indep B) (hj : 1 ≤ j) {y : QVec B.length} {c : ℝ}
    (hy : toSpace y ∈ dual (Common.latticeOf (chol (gramL B) j))) (ne : y ≠ 0) (hc : ‖toSpace y‖ ≤ c) (b) :
    IsOut B b c (.inr (backDual B (chol (gramL B) j) y)) := by
  set M := chol (gramL B) j
  have det : IsUnit (gramL B).det := hB.posDef.isUnit_det
  set x := (gramL B)⁻¹ *ᵥ (Mᵀ *ᵥ y) with hx
  have coeffs : backDual B M y = x ᵥ* rowsOf B := by
    rw [backDual, Common.dualOf, ← mulVec_mulVec, mulVec_transpose]
    rfl
  have gram : gramL B *ᵥ x = Mᵀ *ᵥ y := by rw [hx, mulVec_inv_cancel _ det]
  have pairing (w : Fin B.length → ℚ) :
      inner ℝ (toSpace (x ᵥ* rowsOf B)) (toSpace (w ᵥ* rowsOf B)) = inner ℝ (toSpace y) (toSpace (M *ᵥ w)) := by
    rw [inner_toSpace, inner_toSpace, dotProduct_mulVec y, ← mulVec_transpose M, ← gram, gramL, Common.colGram,
      ← mulVec_mulVec, mulVec_transpose, mulVec_transpose, ← mulVec_transpose (rowsOf B) w, dotProduct_mulVec]
  rw [coeffs]
  refine ⟨mem_dual.2 ⟨?_, fun w hw => ?_⟩, fun zero => ne ?_, le_trans ?_ hc⟩
  · rw [sp_latL, vecR_vecMul]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · obtain ⟨_, mem, rfl⟩ := exists_of_mem_latL hw
    obtain ⟨z, rfl⟩ := mem_spanZ_iff.1 mem
    rw [pairing]
    exact (mem_dual.1 hy).2 _ (Common.mulVec_mem_latP _ z)
  · have x0 : x = 0 := vecMul_injective_iff.2 (indep_iff_rat.1 hB) (zero.trans (zero_vecMul _).symm)
    refine mulVec_injective_of_det_ne_zero (det_transpose M ▸ (isBasis_chol hB hj).det_ne_zero) ?_
    rw [mulVec_zero, ← gram, x0, mulVec_zero]
  · have sq_le : ‖toSpace (x ᵥ* rowsOf B)‖ ^ 2 ≤ ‖toSpace y‖ * ‖toSpace (x ᵥ* rowsOf B)‖ :=
      calc _ = inner ℝ (toSpace y) (toSpace (M *ᵥ x)) := by rw [← pairing, real_inner_self_eq_norm_sq]
        _ ≤ ‖toSpace y‖ * ‖toSpace (M *ᵥ x)‖ := real_inner_le_norm ..
        _ ≤ _ := by
          gcongr
          rw [vecR_vecMul, Common.pt_mulVec, ← one_mul ‖∑ i, _ • fam B i‖]
          exact (familyDistorts_chol hB hj).upper _
    nlinarith [norm_nonneg (toSpace y), norm_nonneg (toSpace (x ᵥ* rowsOf B))]

theorem transfers_via {K : ℕ → Prop} (hL : AnswersBy L 𝒪) (h : 𝒪.Solves (.all K (Transfer g g' A H)) (1 / 2))
    (hj : 1 ≤ j) : Transfers L (transVia (n := n) j) (g / √(1 - 2⁻¹ ^ j)) g' A H K := by
  intro B T hB len hT hA hH
  set M := chol (gramL B) j
  refine (wp_cholText_bind hB.posDef _).trans_le ?_
  refine prob_query hL h (x := ⟨B.length, M, T⟩)
    (f := Sum.map (fun v => List.ofFn fun i => back B M (v i)) (backDual B M)) (P := IsOut B _ _)
    ⟨len, isBasis_chol hB hj, hT, (EReal.coe_le_coe (area_chol hB hj _)).trans hA,
      (EReal.coe_le_coe (height_chol hB hj _)).trans hH⟩ ?_
  rintro (v | y) hy
  · rw [div_mul_eq_mul_div]
    exact isOut_back hB hj hy.1 hy.2 _
  · obtain ⟨mem, ne, short⟩ := hy
    exact isOut_backDual hB hj mem ne short _

/-- P03 Remark 15.3, for an algorithm as in Definition 15.2 in the ranks with `K`. -/
theorem nonsquare {K : ℕ → Prop} (h : (𝒪.clip bd).Solves (.all K (Transfer g g' A H)) (1 / 2)) (hg : 0 ≤ g) :
    Transfers (Common.askLaws bd 𝒪.spec) (transVia (n := n) 7) (2 ^ (0.01 : ℝ) * g) g' A H K := by
  have factor : (√(1 - 2⁻¹ ^ 7))⁻¹ < (2 : ℝ) ^ (0.01 : ℝ) := by interval
  refine (transfers_via answersBy_askLaws h (by norm_num)).mono ?_ le_rfl le_rfl le_rfl fun _ => id
  grw [div_eq_inv_mul, factor.le]

/-! ## Outputs exist -/

/-- Rational vectors that attain the successive minima. -/
theorem exists_isFull_le_lam (hB : Indep B) :
    ∃ v, IsFull (latL B) (fam v) ∧ ∀ x ∈ v, ‖toSpace x‖ ≤ successiveMinimum (latL B) B.length := by
  obtain ⟨u, hu, norm_eq⟩ := exists_isFull_lam hB.isLat
  choose w _ hw using fun i => exists_of_mem_latL (hu.mem i)
  obtain rfl : (fun i => toSpace (w i)) = u := funext hw
  refine ⟨List.ofFn w, isFull_ofFn rfl ((Common.linearIndependent_pt).1 hu.indep) hu.mem,
    List.forall_mem_ofFn_iff.2 fun i => ?_⟩
  exact (norm_eq i).trans_le (lam_mono hB.isLat (i.2.trans_eq hB.rk_latL) hB.rk_latL.ge)

/-- PAPER. P03 Section 15: for `g g' = n` an output of one of the two kinds exists. -/
theorem exists_isOut (hB : Indep B) (h0 : B ≠ []) (hg : 0 < g) (e : g * g' = B.length) {T : ℝ} (hT : 0 < T) :
    ∃ o, IsOut B (g * T) (g' / T) o := by
  have hX : IsDiscreteLattice (latL B) := hB.isLat
  have rank : latticeRank (latL B) = B.length := hB.rk_latL
  have one_le : 1 ≤ latticeRank (latL B) := rank ▸ List.length_pos_iff.2 h0
  obtain short | long := le_or_gt (successiveMinimum (latL B) B.length) (g * T)
  · obtain ⟨v, full, le⟩ := exists_isFull_le_lam hB
    exact ⟨.inl v, full, fun x hx => (le x hx).trans short⟩
  · have ne : dual (latL B) ≠ ⊥ := hX.isLat_dual.one_le_rk_iff.1 (hX.rk_dual ▸ one_le)
    obtain ⟨⟨y, ⟨mem, y0⟩, norm_eq⟩, -⟩ := isLeast_lam_one hX.isLat_dual ne
    obtain ⟨w, -, rfl⟩ := exists_of_mem_latL (hB.latL_dualL.2.symm ▸ mem : y ∈ latL (dualL B))
    refine ⟨.inr w, mem, fun zero => y0 (by simp [zero]), ?_⟩
    obtain ⟨-, -, transference⟩ := minkowski_transference hX one_le
    rw [← norm_eq, rank, ← e] at transference
    rw [le_div_iff₀ hT, ← mul_le_mul_iff_right₀ hg]
    calc g * (‖toSpace w‖ * T) = ‖toSpace w‖ * (g * T) := by ring
      _ ≤ ‖toSpace w‖ * successiveMinimum (latL B) B.length := by gcongr
      _ ≤ g * g' := transference

/-- After Definition 15.2: there is such an algorithm if `g g' ≥ nb`, whatever `A` and `H` are. -/
theorem transferExists : TransferExists := by
  rintro g g' A H nb hg e ⟨n, M, T⟩ ⟨⟨one_le : 1 ≤ n, le : n ≤ nb⟩, hM : Common.HasIndependentColumns M, hT : 0 < T, -⟩
  have len : (cols M).length = n := List.length_ofFn
  have hB : Indep (cols M) := indep_cols.2 hM
  have T0 : (0 : ℝ) < T := mod_cast hT
  have factor : n / g ≤ g' := by logs
  obtain ⟨o, ho⟩ := exists_isOut hB (List.ne_nil_of_length_pos (by omega)) hg (g' := n / g)
    (by rw [len, mul_div_cancel₀ _ hg.ne']) T0
  replace ho : IsOut (cols M) (g * T) (g' / T) o := ho.mono le_rfl (by gcongr)
  obtain v | y := o
  · obtain ⟨full, short⟩ := ho
    have card : n = v.length := (full.card.trans (hB.rk_latL.trans len)).symm
    exact ⟨.inl fun i => v[i.cast card], ⟨fun i => lat_eq_latL M ▸ full.mem (i.cast card),
      (indep_iff_rat.1 full.indep).comp _ (Fin.cast_injective card)⟩, fun i => short _ (List.getElem_mem _)⟩
  · exact ⟨.inr y, lat_eq_latL M ▸ ho.1, ho.2⟩

/-! ## Running times -/

/-- `⌈lg x⌉` is computed from the rational number `x²`. -/
theorem ceil_logb {x : ℝ} {y : ℚ} (hx : 0 < x) (e : y = x ^ 2) : ⌈logb 2 x⌉₊ = (Int.clog 4 y).toNat := by
  have y0 : 0 < y := by rw [← Rat.cast_pos (K := ℝ), e]; positivity
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.toNat_le, Nat.ceil_le, ← Int.le_zpow_iff_clog_le (by norm_num) y0]
  constructor <;> intro <;> logs

theorem ceil_profile {T : ℚ} (hB : Indep B) (hT : 0 < T) (k) :
    ⌈max (profile (fam B) k - logb 2 T) 0⌉₊ = (Int.clog 4 (gsSq (gramL B) k / T ^ 2)).toNat := by
  have pos : 0 < ‖gramSchmidt ℝ (fam B) k‖ := norm_gs_pos hB k
  have T0 : (0 : ℝ) < T := mod_cast hT
  rw [← ceil_logb (div_pos pos T0) (by push_cast; rw [hB.isGram.gsSq_eq, div_pow]), logb_div pos.ne' T0.ne']
  exact eq_of_forall_ge_iff fun A => by simp [Nat.ceil_le, profile]

variable {Γ : Ctx} {n j : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))} {T x : Γ.ι → ℚ} {M : ∀ i, QMat (B i).length}
  {v : ∀ i, QVec (B i).length}

@[poly] theorem rad_norm {x : ∀ i, QVec (n i)} (hx : Poly Γ x) : PolyRad Γ fun i => ‖toSpace (x i)‖ :=
  .of_sq (poly_normSq hx) (fun _ => norm_nonneg _) fun _ => norm_vecR_sq _

private theorem poly_back (hn : PolyU Γ n) (hB : Poly Γ B) (hM : Poly Γ fun i => (M i)⁻¹) (hv : Poly Γ v) :
    Poly Γ fun i => back (B i) (M i) (v i) :=
  have coefficients := QL.Poly.mulVec (.const 1) hM hv
  .resize_htVec (.const 1) (.fin hn) ((coefficients.leafCount.add hB.leafCount).add coefficients.leafCount)
    (fun i => ((HtOn.values _).dot (ht_rowsOf (B i)) (card_le_two_pow_leafCount _)).mono fun _ ⟨j, e⟩ =>
      ⟨_, _, fun l => ⟨l, rfl⟩, fun l => ⟨l, j, rfl⟩, e⟩)
    (.vecMul (.const 1) (.fin hn) coefficients (poly_rowsOf hB))

/-- The matrix is inverted once for all vectors. -/
@[poly] theorem Poly.backAll {w : ∀ i, Fin (B i).length → QVec (B i).length} (hn : PolyU Γ n) (hB : Poly Γ B)
    (hM : Poly Γ M) (hw : Poly Γ w) : Poly Γ fun i => List.ofFn fun l => back (B i) (M i) (w i l) :=
  hM.matrix_inv.share fun inverse => .list_ofFn hM.enum_of_matrix.un.weaken
    (poly_back hn.weaken.weaken hB.weaken.weaken inverse.weaken (hw.weaken.weaken.app .var))

@[poly] theorem Poly.backDual (hn : PolyU Γ n) (hB : Poly Γ B) (hM : Poly Γ M) (hv : Poly Γ v) :
    Poly Γ fun i => P03.backDual (B i) (M i) (v i) :=
  by poly [P03.backDual]

/-- P03 Lemma B.1, the running time. -/
theorem brisk_cholText {r : Γ.ι → ℕ} {G : ∀ i, QMat (r i)} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} (hr : PolyEnum Γ fun i => Fin (r i)) (hj : PolyU Γ j) (hG : Poly Γ G)
    (pos : ∀ i, (G i).PosDef) :
    Brisk Γ ans fun i => cholText (G i) (j i) := by
  exact .resize_sure (.bind (Alg.feas_ldl hG pos) (.step _ (by poly)))
    (poly_cholBelow hj hG pos hr (hr.enumCard.bd.mul hr.enumCard.bd)).small fun i => sure_cholText (pos i)

/-- The running time in Remark 15.3. -/
@[poly] theorem Brisk.transVia {bd : Γ.ι → TransQ → ℕ} (hn : PolyU Γ n) (hj : PolyU Γ j) (hB : Poly Γ B)
    (hT : Poly Γ T) (hb : PBd (Γ.all fun _ => TransQ) fun p => bd p.1 p.2.1) (h : ∀ i, Indep (B i)) :
    Brisk Γ (fun i => askAns (bd i)) fun i => P03.transVia (j i) (B i) (T i) := by
  let Δ := Γ.ext (fun i => QMat (B i).length) fun i => (cholText (gramL (B i)) (j i)).Out (askAns (O := TransA) (bd i))
  have input : Poly Δ fun p => (⟨(B p.1).length, p.2.1, T p.1⟩ : TransQ) :=
    .sigma_mk (τ := fun _ n => QMat n × ℚ) (by poly) (Poly.var.mk hT.weaken)
  have members := enum_members hn hB h
  refine (brisk_cholText members hj (poly_gramL hB members) fun i => (h i).posDef).bind
    (.bind (Common.feas_query (O := fun _ => TransA) input (hb.le (Ctx.Le.refl.ext.cut input fun _ => trivial)))
      (.step _ ?_))
  poly

variable (lengths : Poly Γ fun i => List.ofFn (gsSq (gramL (B i)))) (hT : Poly Γ T) (hx : Poly Γ x)
  (h : ∀ i, Indep (B i)) (pos : ∀ i, 0 < T i) (pos' : ∀ i, 0 < x i)
include lengths hT hx h pos pos'

/-- The test `A_B(t) ≤ lg x` is a comparison of rational numbers. -/
theorem Poly.area_le : Poly Γ fun i => area (fam (B i)) (logb 2 (T i)) ≤ logb 2 (x i) := by
  have hP : Poly Γ fun i => ∏ k, max 1 (gsSq (gramL (B i)) k / T i ^ 2) :=
    (Poly.list_prod (.const 1) (lengths.list_map (f := fun i g => max 1 (g / T i ^ 2)) (by poly))).congr fun _ => by
      rw [List.map_ofFn, List.prod_ofFn]
      rfl
  refine QL.Poly.congr_iff (hP.rat_le (hx.rat_pow (.const (UnaryNumber.mk 2)))) fun i => ?_
  have x0 : (0 : ℝ) < x i := mod_cast pos' i
  have T0 : (0 : ℝ) < T i := mod_cast pos i
  rw [area_le_logb (h i) T0 x0, ← Rat.cast_le (K := ℝ), ← sq_le_sq₀ (by positivity) x0.le, ← Finset.prod_pow]
  push_cast
  congr! 2 with k
  rw [(h i).isGram.gsSq_eq, ← div_pow, (pow_left_monotoneOn (n := 2)).map_max (by simp) (by simp; positivity), one_pow]

/-- So is the test `H_B(t) ≤ lg x`. -/
theorem Poly.height_le (h0 : ∀ i, B i ≠ []) : Poly Γ fun i => height (fam (B i)) (logb 2 (T i)) ≤ logb 2 (x i) := by
  have hM : Poly Γ fun i => gsMaxSq (B i) := lengths.rat_foldr_max
  refine QL.Poly.congr_iff (R := fun i => gsMaxSq (B i) / T i ^ 2 ≤ x i ^ 2) (by poly) fun i => ?_
  have x0 : (0 : ℝ) < x i := mod_cast pos' i
  have T0 : (0 : ℝ) < T i := mod_cast pos i
  have gs0 : 0 < maxGramSchmidtNorm (fam (B i)) := (h i).maxGramSchmidtNorm_pos (h0 i)
  rw [height_le_logb gs0 T0 x0, ← Rat.cast_le (K := ℝ), ← sq_le_sq₀ (by positivity) x0.le]
  push_cast
  rw [(h i).gsMaxSq_eq, div_pow]

end QL.P03
